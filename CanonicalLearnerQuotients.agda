{-# OPTIONS
--erased-funext
--erased-quotients
--erased-propext
--prop
--no-projection-like
--no-fast-reduce
#-}

module CanonicalLearnerQuotients where

open import Agda.Primitive using (Level ; lzero ; lsuc ; _⊔_ ; Prop) public
open import Agda.Builtin.Equality public
open import Agda.Builtin.String using () renaming (String to ReflString)
open import Haskell.Prelude hiding (_/_)
open import Agda.Builtin.Erased.Quotient public
open import Agda.Builtin.Reflection public
  using
    ( Name; primQNameEquality; primShowQName
    ; visible; hidden; instance′
    ; relevant
    ; ArgInfo; arg-info; Arg; arg
    ; modality; Quantity; quantity-0; quantity-ω
    ; Term; var; con; def; lam; pat-lam; lit; meta; unknown; agda-sort
    ; Clause; clause; absurd-clause
    ; Definition; function; data-type; record-type; data-cons; axiom; prim-fun
    ; strErr
    ; TC; bindTC; returnTC; unify; typeError; quoteTC; getDefinition; getType; withReconstructed
    )
import Agda.Builtin.Reflection as Refl

module PublicAgdaPrimitive = Agda.Primitive
module PublicEquality = Agda.Builtin.Equality
module PublicBuiltinString = Agda.Builtin.String
module PublicHaskellPrelude = Haskell.Prelude
module PublicErasedQuotient = Agda.Builtin.Erased.Quotient
module PublicReflection = Refl

-- Lift a representative-level function once. qrec discharges every later
-- representative-independence proof from this single respectfulness premise.
@0 quotientConstantTransport :
  ∀ {a b : Level} {A : Set a} {B : Set b} {x y : A} ->
  (p : x ≡ y) -> (v : B) ->
  subst (λ _ -> B) p v ≡ v
quotientConstantTransport refl _ = refl

@0 quotientEqTrans :
  ∀ {b : Level} {B : Set b} {x y z : B} ->
  x ≡ y -> y ≡ z -> x ≡ z
quotientEqTrans refl yz = yz

@0 quotientLift :
  ∀ {a r b : Level} {A : Set a} {@0 R : A -> A -> Set r} {B : Set b} ->
  (f : A -> B) ->
  @0 Is-set B ->
  @0 (∀ {x y} -> R x y -> f x ≡ f y) ->
  A / R -> B
quotientLift {a} {r} {b} {A} {R} {B} f setB respects =
  qrec {a = a} {r = r} {p = b}
    (λ (_ : A / R) -> B) f
    (λ {x} {y} rel ->
      quotientEqTrans (quotientConstantTransport (resp rel) (f x)) (respects rel))
    (λ _ -> setB)

@0 quotientLiftPoint :
  ∀ {a r b : Level} {A : Set a} {@0 R : A -> A -> Set r} {B : Set b} ->
  (f : A -> B) -> (@0 setB : Is-set B) ->
  (@0 respects : ∀ {x y} -> R x y -> f x ≡ f y) ->
  (x : A) -> quotientLift f setB respects [ x ] ≡ f x
quotientLiftPoint f setB respects x = refl



-- Equality symmetry remains an erased proof-level operation.
@0 quotientEqSym :
  ∀ {b : Level} {B : Set b} {x y : B} ->
  x ≡ y -> y ≡ x
quotientEqSym refl = refl

-- Reflected representative rewriting.
--
-- The macro searches the local telescope for either:
--   * a proof of the requested equality itself;
--   * a representative relation proof r, yielding resp r; or
--   * the reverse of resp r.
--
-- Every candidate is checked against the actual goal by Agda's kernel.
-- Reflection only builds candidates; it does not trust syntactic matching
-- or introduce a new equality principle.
module ReflectedRewrite where

  private
    instance
      iIsStringRefl : IsString ReflString
      iIsStringRefl .IsString.Constraint _ = ⊤
      iIsStringRefl .IsString.fromString s = s

  infixl 1 _>>=R_
  _>>=R_ :
    ∀ {a b : Level} {A : Set a} {B : Set b} ->
    TC A -> (A -> TC B) -> TC B
  _>>=R_ = bindTC

  -- Make the erased quotient relation explicit in the reflected spine.
  -- This avoids asking Agda to infer an erased relation parameter from
  -- quotient equality, where that information is intentionally irrelevant.
  @0 quotientRespExplicit :
    ∀ {a r : Level} {A : Set a} ->
    (@0 R : A -> A -> Set r) -> (x y : A) ->
    R x y -> [ x ] ≡ [ y ]
  quotientRespExplicit {A = A} R x y relation =
    resp {A = A} {R = R} {x = x} {y = y} relation

  reverseArgs : List (Arg Term) -> List (Arg Term)
  reverseArgs args = reverseAcc args []
    where
      reverseAcc :
        List (Arg Term) -> List (Arg Term) -> List (Arg Term)
      reverseAcc [] acc = acc
      reverseAcc (arg info term ∷ rest) acc =
        reverseAcc rest (arg info term ∷ acc)

  isVisible : ArgInfo -> Bool
  isVisible (arg-info visible _) = True
  isVisible (arg-info hidden _) = False
  isVisible (arg-info instance′ _) = False

  applyExplicit : Name -> List Term -> Refl.Type -> Term
  applyExplicit fn explicitArgs ty = def fn (collect ty explicitArgs [])
    where
      collect :
        Refl.Type -> List Term -> List (Arg Term) -> List (Arg Term)
      collect (Refl.pi (arg info _) (Refl.abs _ codomain)) supplied revArgs
        with isVisible info | supplied
      ... | True  | [] =
        collect codomain [] (arg info unknown ∷ revArgs)
      ... | True  | term ∷ terms =
        collect codomain terms (arg info term ∷ revArgs)
      ... | False | _ =
        collect codomain supplied (arg info unknown ∷ revArgs)
      collect _ _ revArgs = reverseArgs revArgs

  applyByName : Name -> List Term -> TC Term
  applyByName fn args =
    withReconstructed True (getType fn) >>=R λ ty ->
      returnTC (applyExplicit fn args ty)

  respTermFromType : Nat -> Term -> TC Term
  respTermFromType index (var relationIndex (arg _ x ∷ arg _ y ∷ [])) =
    applyByName (quote quotientRespExplicit)
      (var relationIndex [] ∷ x ∷ y ∷ var index [] ∷ [])
  respTermFromType index (def relationName (arg _ x ∷ arg _ y ∷ [])) =
    applyByName (quote quotientRespExplicit)
      (def relationName [] ∷ x ∷ y ∷ var index [] ∷ [])
  respTermFromType index (con relationName (arg _ x ∷ arg _ y ∷ [])) =
    applyByName (quote quotientRespExplicit)
      (con relationName [] ∷ x ∷ y ∷ var index [] ∷ [])
  respTermFromType _ _ =
    typeError
      (strErr "reflectedRewrite: witness type is not a binary relation application" ∷ [])

  respTerm : Nat -> TC Term
  respTerm index =
    Refl.inferType (var index []) >>=R λ witnessType ->
      respTermFromType index witnessType

  solveWith : Term -> Term -> TC ⊤
  solveWith candidate hole =
    withReconstructed True
      (Refl.inferType hole >>=R λ target ->
       Refl.checkType candidate target >>=R λ checked ->
       unify hole checked)


  tryExact : Nat -> Term -> TC ⊤
  tryExact index hole =
    solveWith (var index []) hole

  tryResp : Nat -> Term -> TC ⊤
  tryResp index hole =
    respTerm index >>=R λ candidate ->
      solveWith candidate hole

  trySymResp : Nat -> Term -> TC ⊤
  trySymResp index hole =
    respTerm index >>=R λ candidate ->
      applyByName (quote quotientEqSym) (candidate ∷ []) >>=R λ reversed ->
        solveWith reversed hole

  tryCandidate : Nat -> Term -> TC ⊤
  tryCandidate index hole =
    Refl.catchTC
      (tryExact index hole)
      (Refl.catchTC
        (tryResp index hole)
        (trySymResp index hole))

  reverseTelescope : Refl.Telescope -> Refl.Telescope
  reverseTelescope telescope = reverseAcc telescope []
    where
      reverseAcc : Refl.Telescope -> Refl.Telescope -> Refl.Telescope
      reverseAcc [] acc = acc
      reverseAcc (entry ∷ rest) acc = reverseAcc rest (entry ∷ acc)

  searchContext : Nat -> Refl.Telescope -> Term -> TC ⊤
  searchContext _ [] _ =
    typeError
      (strErr "reflectedRewrite: no local equality or quotient relation witness matches this goal" ∷ [])
  searchContext index (_ ∷ rest) hole =
    Refl.catchTC
      (tryCandidate index hole)
      (searchContext (suc index) rest hole)

  macro
    reflectedRewrite : Term -> TC ⊤
    reflectedRewrite hole =
      Refl.workOnTypes
        (withReconstructed True
          (Refl.getContext >>=R λ context ->
            searchContext zero (reverseTelescope context) hole))

open ReflectedRewrite public

-- Regression checks: forward and reverse representative witnesses both
-- elaborate through the builtin quotient constructor's erased resp proof.
@0 reflectedRewriteForwardCheck :
  ∀ {a r : Level} {A : Set a} {@0 R : A -> A -> Set r} {x y : A} ->
  R x y -> [ x ] ≡ [ y ]
reflectedRewriteForwardCheck relation = reflectedRewrite

@0 reflectedRewriteBackwardCheck :
  ∀ {a r : Level} {A : Set a} {@0 R : A -> A -> Set r} {x y : A} ->
  R y x -> [ x ] ≡ [ y ]
reflectedRewriteBackwardCheck relation = reflectedRewrite
