{
  description = "Self-contained affine learner, checked and extracted with Agda2HS";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/2074cc672349f14240fb7ea90d509e0b643e9dd4";
    agda = {
      url = "github:agda/agda/v2.9.0";
      flake = false;
    };
    agda2hs-upstream = {
      url = "github:agda/agda2hs/3d1e377a6926bb37f2d776b55a8823b21b33d222";
      inputs.nixpkgs.follows = "nixpkgs";
      inputs.agda.follows = "agda";
    };
  };

  outputs = { nixpkgs, agda, agda2hs-upstream, ... }:
    let
      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "x86_64-darwin"
        "aarch64-darwin"
      ];
      forAllSystems = nixpkgs.lib.genAttrs systems;
      pkgsFor = system: import nixpkgs { inherit system; };

      # Agda2HS 1.5's own Nix flake builds with pkgs.haskellPackages.
      # At this locked Nixpkgs revision, that resolves to GHC 9.10.3.
      # Pin the identical package set for standalone Agda and generated Haskell.
      haskellPackagesFor = system:
        (pkgsFor system).haskell.packages.ghc9103;

      ghcFor = system:
        let haskellPackages = haskellPackagesFor system;
        in (haskellPackages.ghcWithPackages.override {
          useLLVM = false;
        }) (_ps: [ ]);

      # All interactive and CI invocations use the same native GHC flags.
      ghcCommandFor = system:
        let
          pkgs = pkgsFor system;
          ghc = ghcFor system;
          # Match Agda2HS 1.5's Nix-selected GHC 9.10.3. Keep FMA disabled:
          # -mavx2 does not imply -mfma, avoiding fused intermediate rounding.
          cpuFlags = if pkgs.stdenv.hostPlatform.isx86_64 then "-mavx2" else "";
        in pkgs.writeShellApplication {
          name = "ghc";
          runtimeInputs = [ ghc ];
          text = ''
            actual_version="$("${ghc}/bin/ghc" --numeric-version)"
            echo "Nix-selected GHC: $actual_version"
            if [[ "$actual_version" != "9.10.3" ]]; then
              echo "Expected Agda2HS Nix compiler GHC 9.10.3, got $actual_version" >&2
              exit 1
            fi
            exec ${ghc}/bin/ghc -O2 -fasm ${cpuFlags} "$@"
          '';
        };

      # Build standalone Agda from the exact source revision used by Agda2HS.
      agdaFor = system:
        let haskellPackages = haskellPackagesFor system;
        in haskellPackages.callCabal2nix "Agda" agda { };

      baseLibFor = system:
        agda2hs-upstream.packages.${system}.base-lib;

      toolFor = system:
        let
          pkgs = pkgsFor system;
          baseLib = baseLibFor system;
          ghc = ghcFor system;
          # The pinned Agda2HS executable uses setNumCapabilities for -jN.
          # Its upstream Cabal stanza only has -rtsopts, so build the actual
          # compiler executable with -threaded before wrapping it.
          compiler = agda2hs-upstream.lib.${system}.agda2hs-hs.overrideAttrs (old: {
            postPatch = (old.postPatch or "") + ''
              substituteInPlace agda2hs.cabal \
                --replace-fail \
                  'ghc-options:         -Werror -Werror=unused-imports -rtsopts' \
                  'ghc-options:         -threaded -Werror -Werror=unused-imports -rtsopts'
            '';
          });
          libraryFile = pkgs.writeText "agda2hs-libraries" "${baseLib}/base.agda-lib";
        in pkgs.runCommand "agda2hs-threaded-${compiler.version}" {
          nativeBuildInputs = [ pkgs.makeWrapper ];
          passthru.unwrapped = compiler;
        } ''
          mkdir -p "$out/bin"
          makeWrapper ${compiler}/bin/agda2hs "$out/bin/agda2hs" \
            --add-flags "--with-compiler=${ghc}/bin/ghc" \
            --add-flags "--library-file=${libraryFile}"
        '';

      agda2hsCommand = system:
        let
          pkgs = pkgsFor system;
          tool = toolFor system;
          baseLib = baseLibFor system;
          ghc = ghcFor system;
        in
        pkgs.writeShellApplication {
          name = "agda2hs";
          runtimeInputs = [
            tool
            baseLib
            ghc
            pkgs.coreutils
            pkgs.findutils
          ];
          text = ''
            base_lib_file="$(find "${baseLib}" -name '*.agda-lib' -print -quit)"
            if [[ -z "$base_lib_file" ]]; then
              echo "agda2hs base library descriptor not found" >&2
              exit 1
            fi

            base_root="$(dirname "$base_lib_file")"
            cache_root="''${XDG_CACHE_HOME:-$HOME/.cache}/agda2hs-base/$(basename "$base_root")"
            if [[ ! -f "$cache_root/.cache-source" ]] || [[ "$(cat "$cache_root/.cache-source" 2>/dev/null || true)" != "$base_root" ]]; then
              tmp_root="''${cache_root}.tmp"
              rm -rf "$tmp_root"
              mkdir -p "$(dirname "$cache_root")" "$tmp_root"
              cp -RL "$base_root/." "$tmp_root/"
              chmod -R u+rwX "$tmp_root"
              printf '%s\n' "$base_root" > "$tmp_root/.cache-source"
              rm -rf "$cache_root"
              mv "$tmp_root" "$cache_root"
            fi

            version="$(${tool}/bin/agda2hs --disable-backend --numeric-version)"
            data_root="''${XDG_CACHE_HOME:-$HOME/.cache}/agda-data/$version"
            mkdir -p "$data_root"
            export Agda_datadir="$data_root"

            if [[ ! -d "$Agda_datadir/lib/prim" ]]; then
              ${tool}/bin/agda2hs --disable-backend --setup
            fi

            exec ${tool}/bin/agda2hs \
              --config "${./.ci/agda/agda2hs.yaml}" \
              -i "$cache_root" -i . "$@"
          '';
        };
    in
    {
      packages = forAllSystems (system:
        let command = agda2hsCommand system;
        in {
          agda = agdaFor system;
          agda2hs = command;
          default = command;
        });

      apps = forAllSystems (system:
        let command = agda2hsCommand system;
        in {
          agda2hs = {
            type = "app";
            program = "${command}/bin/agda2hs";
          };
          default = {
            type = "app";
            program = "${command}/bin/agda2hs";
          };
        });

      devShells = forAllSystems (system:
        let
          pkgs = pkgsFor system;
          ghc = ghcCommandFor system;
          command = agda2hsCommand system;
          agdaPackage = agdaFor system;
        in {
          agda-ci = pkgs.mkShell {
            packages = [ agdaPackage command ghc ];
          };
          default = pkgs.mkShell {
            packages = [ command ghc ];
          };
        });
    };
}
