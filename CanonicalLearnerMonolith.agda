{-# OPTIONS
--erasure
--no-projection-like
--prop
--sized-types
--no-eta-equality
--type-in-type
#-}

-- https://agda.github.io/agda2hs/tutorials.html

module CanonicalLearnerMonolith where

open import Agda.Primitive using (Level ; lzero ; lsuc ; _⊔_ ; Prop) public
open import Agda.Builtin.Reflection public hiding (Type; abs; absurd; pi)
open import Haskell.Prelude public hiding (Double)
open import Haskell.Extra.Sigma public
open import Haskell.Prim.Thunk public hiding (↑_)

module PublicAgdaPrimitive = Agda.Primitive
module Refl = Agda.Builtin.Reflection
module PublicHaskellPrelude = Haskell.Prelude
module PublicThunk = Haskell.Prim.Thunk


{-
  ============================================================================
  SECTION I. SHARED FOUNDATIONS
  ============================================================================
-}
natLeBool : Nat -> Nat -> Bool
natLeBool left right = not (right < left)

{-# COMPILE AGDA2HS natLeBool #-}

{-
  Explicit duplicators for the scalar types admitted by the affine
  runtime. Their semantics are defined here, once, and extracted directly.
-}
dupInt : Int -> (Int × Int)
dupInt x = x , x

dupInteger : Integer -> (Integer × Integer)
dupInteger x = x , x

dupNat : Nat -> (Nat × Nat)
dupNat x = x , x

dupBool : Bool -> (Bool × Bool)
dupBool x = x , x

@0 dupIntSpec : ∀ x -> dupInt x ≡ (x , x)
dupIntSpec x = refl

@0 dupIntegerSpec : ∀ x -> dupInteger x ≡ (x , x)
dupIntegerSpec x = refl

@0 dupNatSpec : ∀ x -> dupNat x ≡ (x , x)
dupNatSpec x = refl

@0 dupBoolSpec : ∀ x -> dupBool x ≡ (x , x)
dupBoolSpec x = refl

{-# COMPILE AGDA2HS dupInt #-}
{-# COMPILE AGDA2HS dupInteger #-}
{-# COMPILE AGDA2HS dupNat #-}
{-# COMPILE AGDA2HS dupBool #-}

-- One generic affine split; caller supplies a duplicator for a permitted scalar.
withPair : ∀ {a b c : Set} -> (a × b) -> (a -> b -> c) -> c
withPair (x , y) k = k x y

split2 :
  ∀ {a b : Set} ->
  (a -> a × a) -> a -> (a -> a -> b) -> b
split2 duplicate x k = withPair (duplicate x) k

{-# COMPILE AGDA2HS withPair #-}
{-# COMPILE AGDA2HS split2 #-}

-- Haskell record fields remain lazy in the shared GHC wrapper; use the sized thunk directly.
-- A finite traversal spine. Its erased length index proves finite
-- consumption; each runtime node contains only a delayed tail.
data NatRangeStream : (@0 count : Nat) → Set where
  NatRangeDone : NatRangeStream zero
  NatRangeYield :
    ∀ {@0 count : Nat} →
    Thunk (λ _ → NatRangeStream count) ∞ →
    NatRangeStream (suc count)

{-# COMPILE AGDA2HS NatRangeStream #-}


-- Agda2HS rejects zero and suc constructor patterns, so the spine is
-- built from an explicit marker list: the list recursion is structural,
-- the erased count tag is the list's actual lengthNat (definitionally
-- equal to the requested count at runtime), and the constructors keep
-- their index refinement so every existing fold still passes the
-- termination checker. The delayed tail keeps runtime laziness identical
-- to the previous constructor-driven recursion.
{-# TERMINATING #-}
rangeListFromInteger : Integer → List Bool
rangeListFromInteger magnitude =
  if magnitude == 0
  then []
  else True ∷ rangeListFromInteger (magnitude - 1)

rangeList : Nat → List Bool
rangeList count = rangeListFromInteger (toInteger count)

rangeStreamFromList : (xs : List Bool) → NatRangeStream (lengthNat xs)
rangeStreamFromList [] = NatRangeDone
rangeStreamFromList (marker ∷ rest) =
  NatRangeYield
    (Haskell.Prim.Thunk.delay (λ { j } → rangeStreamFromList rest))

{-# COMPILE AGDA2HS rangeListFromInteger #-}
{-# COMPILE AGDA2HS rangeList #-}
{-# COMPILE AGDA2HS rangeStreamFromList #-}



{-
  Finite-width bit operations, defined in Agda over Agda2HS Word and Int.
  Word operations use the full 64-bit representation. The Philox kernel uses
  the same fold at width 32, preserving its four-lane invariant.
-}
-- The powers of two are computed over Integer, and the bit layer works
-- on Integer magnitudes end to end: Nat's conversions would need erased
-- non-negativity proofs that only fire on constructors, and the plain
-- base-library converters (unsafeIntToNat, wordToInteger, integerToWord,
-- Integer.pos) have no Haskell counterparts and would leave dangling
-- references in the generated code.
integerPowerOfTwoFrom :
  ∀ {@0 count : Nat} → NatRangeStream count → Integer → Integer
integerPowerOfTwoFrom NatRangeDone acc = acc
integerPowerOfTwoFrom (NatRangeYield remaining) acc =
  integerPowerOfTwoFrom (remaining .force) (2 * acc)

integerPowerOfTwo : Nat -> Integer
integerPowerOfTwo exponent =
  integerPowerOfTwoFrom (rangeStreamFromList (rangeList exponent)) 1

-- Signed power of two over Integer exponents. Call sites guard the
-- exponent to be non-negative; the zero case also covers any stray
-- non-positive exponent defensively (Nat subtraction would need an
-- erased non-negativity proof that cannot be discharged on a symbol).
{-# TERMINATING #-}
integerPowerOfTwoSigned : Integer -> Integer
integerPowerOfTwoSigned exponent =
  if exponent <= 0
  then 1
  else 2 * integerPowerOfTwoSigned (exponent - 1)

word64Modulus : Integer
word64Modulus = 18446744073709551616

word64Mask : Integer
word64Mask = word64Modulus - 1

-- Word/Integer conversions through the trusted Integral.toInteger and
-- Num.fromInteger class methods only.
word64ToInteger : Word -> Integer
word64ToInteger value = toInteger value

word64FromInteger : Integer -> Word
word64FromInteger value = fromInteger value

{-# COMPILE AGDA2HS integerPowerOfTwoFrom #-}
{-# COMPILE AGDA2HS integerPowerOfTwo #-}
{-# COMPILE AGDA2HS integerPowerOfTwoSigned #-}
{-# COMPILE AGDA2HS word64Modulus #-}
{-# COMPILE AGDA2HS word64Mask #-}
{-# COMPILE AGDA2HS word64ToInteger #-}
{-# COMPILE AGDA2HS word64FromInteger #-}

data BitOperation : Set where
  BitAndOp BitOrOp BitXorOp : BitOperation

{-# COMPILE AGDA2HS BitOperation #-}

applyWordBitOp : BitOperation -> Bool -> Bool -> Bool
applyWordBitOp BitAndOp left right =
  if left then right else False
applyWordBitOp BitOrOp left right =
  if left then True else right
applyWordBitOp BitXorOp left right =
  if left then not right else right

{-# COMPILE AGDA2HS applyWordBitOp #-}

wordBitStep :
  BitOperation ->
  Integer × (Integer × (Integer × Integer)) ->
  Integer ->
  Integer × (Integer × (Integer × Integer))
wordBitStep operation (acc , (left , (right , place))) _ =
  let (leftQuotient , leftBit) = divMod left 2
      (rightQuotient , rightBit) = divMod right 2
      resultBit = applyWordBitOp operation
        (leftBit == 1) (rightBit == 1)
      contribution = if resultBit then place else 0
  in (acc + contribution ,
      (leftQuotient , (rightQuotient , place + place)))

{-# COMPILE AGDA2HS wordBitStep #-}

wordBitStepsFrom :
  ∀ {@0 count : Nat} ->
  BitOperation ->
  NatRangeStream count ->
  Integer × (Integer × (Integer × Integer)) ->
  Integer × (Integer × (Integer × Integer))
wordBitStepsFrom operation NatRangeDone state = state
wordBitStepsFrom operation (NatRangeYield remaining) state =
  wordBitStepsFrom operation (remaining .force)
    (wordBitStep operation state 0)

{-# COMPILE AGDA2HS wordBitStepsFrom #-}

wordBitwise : BitOperation -> Nat -> Word -> Word -> Word
wordBitwise operation width left right =
  let (result , _) =
        wordBitStepsFrom operation (rangeStreamFromList (rangeList width))
          (0 , (word64ToInteger left , (word64ToInteger right , 1)))
  in word64FromInteger result

{-# COMPILE AGDA2HS wordBitwise #-}

andWord64 : Word -> Word -> Word
andWord64 = wordBitwise BitAndOp 64

orWord64 : Word -> Word -> Word
orWord64 = wordBitwise BitOrOp 64

xorWord64 : Word -> Word -> Word
xorWord64 = wordBitwise BitXorOp 64

complementWord64 : Word -> Word
complementWord64 value =
  xorWord64 value (word64FromInteger word64Mask)

shiftLWord64 : Word -> Integer -> Word
shiftLWord64 value amount =
  if amount < 64
  then word64FromInteger
    (mod (word64ToInteger value * integerPowerOfTwoSigned amount) word64Modulus)
  else word64FromInteger 0

shiftRWord64 : Word -> Integer -> Word
shiftRWord64 value amount =
  if amount < 64
  then word64FromInteger
    (div (word64ToInteger value) (integerPowerOfTwoSigned amount))
  else word64FromInteger 0

rotateLWord64 : Word -> Integer -> Word
rotateLWord64 value amount =
  let offset = mod amount 64
  in if offset == 0
     then value
     else orWord64
       (shiftLWord64 value offset)
       (shiftRWord64 value (64 - offset))

rotateRWord64 : Word -> Integer -> Word
rotateRWord64 value amount =
  let offset = mod amount 64
  in if offset == 0
     then value
     else orWord64
       (shiftRWord64 value offset)
       (shiftLWord64 value (64 - offset))

bitWord64 : Integer -> Word
bitWord64 index =
  if index < 64
  then word64FromInteger (integerPowerOfTwoSigned index)
  else word64FromInteger 0

testBitWord64 : Word -> Integer -> Bool
testBitWord64 value index =
  if index < 64
  then mod (div (word64ToInteger value) (integerPowerOfTwoSigned index)) 2 == 1
  else False

setBitWord64 : Word -> Integer -> Word
setBitWord64 value index = orWord64 value (bitWord64 index)

clearBitWord64 : Word -> Integer -> Word
clearBitWord64 value index =
  andWord64 value (complementWord64 (bitWord64 index))

complementBitWord64 : Word -> Integer -> Word
complementBitWord64 value index = xorWord64 value (bitWord64 index)

wordPopCountFrom :
  ∀ {@0 count : Nat} ->
  NatRangeStream count -> Integer -> Integer -> Integer
wordPopCountFrom NatRangeDone _ total = total
wordPopCountFrom (NatRangeYield remaining) value total =
  let (quotient , bitValue) = divMod value 2
  in wordPopCountFrom (remaining .force) quotient (total + bitValue)

wordBitLengthFrom :
  ∀ {@0 count : Nat} ->
  NatRangeStream count -> Integer -> Integer -> Integer
wordBitLengthFrom NatRangeDone _ length = length
wordBitLengthFrom (NatRangeYield remaining) value length =
  if value == 0
  then length
  else wordBitLengthFrom (remaining .force) (div value 2) (length + 1)

wordTrailingZerosFrom :
  ∀ {@0 count : Nat} ->
  NatRangeStream count -> Integer -> Integer -> Integer
wordTrailingZerosFrom NatRangeDone _ count = count
wordTrailingZerosFrom (NatRangeYield remaining) value count =
  if value == 0
  then count
  else if mod value 2 == 0
       then wordTrailingZerosFrom
         (remaining .force) (div value 2) (count + 1)
       else count

popCountWord64 : Word -> Integer
popCountWord64 value =
  wordPopCountFrom (rangeStreamFromList (rangeList 64)) (word64ToInteger value) 0

countLeadingZerosWord64 : Word -> Integer
countLeadingZerosWord64 value =
  if word64ToInteger value == 0
  then 64
  else 64 - wordBitLengthFrom (rangeStreamFromList (rangeList 64)) (word64ToInteger value) 0

countTrailingZerosWord64 : Word -> Integer
countTrailingZerosWord64 value =
  if word64ToInteger value == 0
  then 64
  else wordTrailingZerosFrom (rangeStreamFromList (rangeList 64)) (word64ToInteger value) 0

finiteBitSizeWord64 : Nat
finiteBitSizeWord64 = 64

isSignedWord64 : Bool
isSignedWord64 = False

zeroBitsWord64 : Word
zeroBitsWord64 = word64FromInteger 0

{-# COMPILE AGDA2HS andWord64 #-}
{-# COMPILE AGDA2HS orWord64 #-}
{-# COMPILE AGDA2HS xorWord64 #-}
{-# COMPILE AGDA2HS complementWord64 #-}
{-# COMPILE AGDA2HS shiftLWord64 #-}
{-# COMPILE AGDA2HS shiftRWord64 #-}
{-# COMPILE AGDA2HS rotateLWord64 #-}
{-# COMPILE AGDA2HS rotateRWord64 #-}
{-# COMPILE AGDA2HS bitWord64 #-}
{-# COMPILE AGDA2HS testBitWord64 #-}
{-# COMPILE AGDA2HS setBitWord64 #-}
{-# COMPILE AGDA2HS clearBitWord64 #-}
{-# COMPILE AGDA2HS complementBitWord64 #-}
{-# COMPILE AGDA2HS wordPopCountFrom #-}
{-# COMPILE AGDA2HS wordBitLengthFrom #-}
{-# COMPILE AGDA2HS wordTrailingZerosFrom #-}
{-# COMPILE AGDA2HS popCountWord64 #-}
{-# COMPILE AGDA2HS countLeadingZerosWord64 #-}
{-# COMPILE AGDA2HS countTrailingZerosWord64 #-}
{-# COMPILE AGDA2HS finiteBitSizeWord64 #-}
{-# COMPILE AGDA2HS isSignedWord64 #-}
{-# COMPILE AGDA2HS zeroBitsWord64 #-}

intToWord64Bits : Int -> Word
intToWord64Bits value = fromInteger (toInteger value)

word64BitsToInt : Word -> Int
word64BitsToInt value = fromInteger (toInteger value)

andInt64 : Int -> Int -> Int
andInt64 left right =
  word64BitsToInt (andWord64 (intToWord64Bits left) (intToWord64Bits right))

orInt64 : Int -> Int -> Int
orInt64 left right =
  word64BitsToInt (orWord64 (intToWord64Bits left) (intToWord64Bits right))

xorInt64 : Int -> Int -> Int
xorInt64 left right =
  word64BitsToInt (xorWord64 (intToWord64Bits left) (intToWord64Bits right))

complementInt64 : Int -> Int
complementInt64 value =
  word64BitsToInt (complementWord64 (intToWord64Bits value))

shiftLInt64 : Int -> Integer -> Int
shiftLInt64 value amount =
  word64BitsToInt (shiftLWord64 (intToWord64Bits value) amount)

shiftRInt64 : Int -> Integer -> Int
shiftRInt64 value amount =
  if amount < 64
  then (let bits = word64ToInteger (intToWord64Bits value)
            shifted = div bits (integerPowerOfTwoSigned amount)
            signFill =
              if value < 0
              then word64Modulus - integerPowerOfTwoSigned (64 - amount)
              else 0
        in word64BitsToInt (word64FromInteger (shifted + signFill)))
  else (if value < 0 then -1 else 0)

rotateLInt64 : Int -> Integer -> Int
rotateLInt64 value amount =
  word64BitsToInt (rotateLWord64 (intToWord64Bits value) amount)

rotateRInt64 : Int -> Integer -> Int
rotateRInt64 value amount =
  word64BitsToInt (rotateRWord64 (intToWord64Bits value) amount)

bitInt64 : Integer -> Int
bitInt64 index = word64BitsToInt (bitWord64 index)

testBitInt64 : Int -> Integer -> Bool
testBitInt64 value index = testBitWord64 (intToWord64Bits value) index

setBitInt64 : Int -> Integer -> Int
setBitInt64 value index =
  word64BitsToInt (setBitWord64 (intToWord64Bits value) index)

clearBitInt64 : Int -> Integer -> Int
clearBitInt64 value index =
  word64BitsToInt (clearBitWord64 (intToWord64Bits value) index)

complementBitInt64 : Int -> Integer -> Int
complementBitInt64 value index =
  word64BitsToInt (complementBitWord64 (intToWord64Bits value) index)

popCountInt64 : Int -> Integer
popCountInt64 value = popCountWord64 (intToWord64Bits value)

countLeadingZerosInt64 : Int -> Integer
countLeadingZerosInt64 value = countLeadingZerosWord64 (intToWord64Bits value)

countTrailingZerosInt64 : Int -> Integer
countTrailingZerosInt64 value = countTrailingZerosWord64 (intToWord64Bits value)

finiteBitSizeInt64 : Nat
finiteBitSizeInt64 = 64

isSignedInt64 : Bool
isSignedInt64 = True

zeroBitsInt64 : Int
zeroBitsInt64 = 0

{-# COMPILE AGDA2HS intToWord64Bits #-}
{-# COMPILE AGDA2HS word64BitsToInt #-}
{-# COMPILE AGDA2HS andInt64 #-}
{-# COMPILE AGDA2HS orInt64 #-}
{-# COMPILE AGDA2HS xorInt64 #-}
{-# COMPILE AGDA2HS complementInt64 #-}
{-# COMPILE AGDA2HS shiftLInt64 #-}
{-# COMPILE AGDA2HS shiftRInt64 #-}
{-# COMPILE AGDA2HS rotateLInt64 #-}
{-# COMPILE AGDA2HS rotateRInt64 #-}
{-# COMPILE AGDA2HS bitInt64 #-}
{-# COMPILE AGDA2HS testBitInt64 #-}
{-# COMPILE AGDA2HS setBitInt64 #-}
{-# COMPILE AGDA2HS clearBitInt64 #-}
{-# COMPILE AGDA2HS complementBitInt64 #-}
{-# COMPILE AGDA2HS popCountInt64 #-}
{-# COMPILE AGDA2HS countLeadingZerosInt64 #-}
{-# COMPILE AGDA2HS countTrailingZerosInt64 #-}
{-# COMPILE AGDA2HS finiteBitSizeInt64 #-}
{-# COMPILE AGDA2HS isSignedInt64 #-}
{-# COMPILE AGDA2HS zeroBitsInt64 #-}



{-
  Q28.36 arithmetic uses signed Int storage and arbitrary-precision Integer
  intermediates. The raw scale is 2^36; its signed Int range represents
  [-2^27, 2^27 - 2^-36]. Integer results narrow through Agda2HS' native
  fromInteger conversion, which wraps to the signed 64-bit Int representation.
  Multiplication and division truncate toward zero. fixedDiv and fixedRatio
  require nonzero denominators. fixedSqrt maps nonpositive inputs to zero.
-}
integerPowerFrom :
  ∀ {@0 count : Nat} → NatRangeStream count → Integer → Integer → Integer
integerPowerFrom NatRangeDone acc _ = acc
integerPowerFrom (NatRangeYield remaining) acc base =
  integerPowerFrom (remaining .force) (base * acc) base

integerPower : Nat -> Integer -> Integer
integerPower exponent base =
  integerPowerFrom (rangeStreamFromList (rangeList exponent)) 1 base

integerLog2FromRange :
  ∀ {@0 count : Nat} → NatRangeStream count → Nat → Integer → Nat
integerLog2FromRange NatRangeDone bits _ = bits
integerLog2FromRange (NatRangeYield remaining) bits value =
  if value < 2
  then bits
  else integerLog2FromRange (remaining .force) (suc bits) (quot value 2)

integerLog2FromFuel : Nat -> Nat -> Integer -> Nat
integerLog2FromFuel fuel bits value =
  integerLog2FromRange (rangeStreamFromList (rangeList fuel)) bits value

integerLog2Kernel : Integer -> Nat
integerLog2Kernel value =
  integerLog2FromFuel 130 zero value

integerLog2 : Integer -> Nat
integerLog2 = integerLog2Kernel

{-# COMPILE AGDA2HS integerPowerFrom #-}
{-# COMPILE AGDA2HS integerPower #-}
{-# COMPILE AGDA2HS integerLog2FromFuel #-}
{-# COMPILE AGDA2HS integerLog2FromRange #-}
{-# COMPILE AGDA2HS integerLog2Kernel #-}
{-# COMPILE AGDA2HS integerLog2 #-}

intLog2 : Int -> Int
intLog2 value =
  if value <= 0
  then 0
  else Haskell.Prelude.fromInteger
    (toInteger (integerLog2 (toInteger value)))

{-# COMPILE AGDA2HS intLog2 #-}

fixedScale : Integer
fixedScale = 68719476736

-- Q128 guard scale for the integer exp2 root product.
fixedLogGuardScale : Integer
fixedLogGuardScale = 340282366920938463463374607431768211456

{-# COMPILE AGDA2HS fixedLogGuardScale #-}

fixedScaleSquared : Integer
fixedScaleSquared = fixedScale * fixedScale

fixedMaxInteger : Integer
fixedMaxInteger = 9223372036854775807

fixedMinInteger : Integer
fixedMinInteger = 0 - (fixedMaxInteger + 1)

fixedZero : Int
fixedZero = 0

fixedOne : Int
fixedOne = 68719476736

fixedDiv : Int -> Int -> Int
fixedDiv numerator denominator =
  Haskell.Prelude.fromInteger
    (quot (toInteger numerator * fixedScale)
          (toInteger denominator))

fixedRatio : Int -> Int -> Int
fixedRatio = fixedDiv

fixedMul : Int -> Int -> Int
fixedMul left right =
  Haskell.Prelude.fromInteger
    (quot (toInteger left * toInteger right) fixedScale)

fixedAdd : Int -> Int -> Int
fixedAdd left right = left + right

fixedSub : Int -> Int -> Int
fixedSub left right = left - right

{-
  Pure integer logarithm through the classical log1p series.

  Binary normalization gives m in [1,2). Set z=(m-1)/m, so 0<=z<=1/2
  and log(m)=-log(1-z)=sum_{k>=1} z^k/k. The 48-term rational sum is
  accumulated at Q28.36 × 2^64 guard precision. The omitted tail satisfies
  R_48 <= 1/(49*2^48), less than one Q28.36 raw unit; accumulated
  per-term truncation is below 48/2^64 raw units.

  The same series computes ln(2) at 2^256 precision with 300 terms.
  Its tail is below one 2^256 unit and term truncation is below 300 units.
  fixedLn2Guard uses the resulting lower Q128 integer approximation.
  Both fixedLog and fixedLog1pInteger share this positive-log kernel.
-}
fixedLogSeriesGuardScale : Integer
fixedLogSeriesGuardScale = 18446744073709551616

{-# COMPILE AGDA2HS fixedLogSeriesGuardScale #-}

fixedLog1pSeriesScaled :
  ∀ {@0 count : Nat} →
  NatRangeStream count ->
  Integer -> Integer -> Integer -> Integer -> Integer ->
  Integer -> Integer -> Integer
fixedLog1pSeriesScaled NatRangeDone _ _ _ _ _ _ total = total
fixedLog1pSeriesScaled (NatRangeYield remaining)
  numeratorPower denominatorPower numerator denominator
  index outputScale total =
  let term =
        quot (outputScale * numeratorPower)
             (denominatorPower * index)
  in fixedLog1pSeriesScaled (remaining .force)
       (numeratorPower * numerator)
       (denominatorPower * denominator)
       numerator denominator (index + 1)
       outputScale (total + term)

{-# COMPILE AGDA2HS fixedLog1pSeriesScaled #-}

fixedLogMantissaRaw : Integer -> Int
fixedLogMantissaRaw raw =
  if raw <= fixedScale
  then fixedZero
  else
    let numerator = raw - fixedScale
        denominator = raw
        series = fixedLog1pSeriesScaled (rangeStreamFromList (rangeList 48))
          numerator denominator numerator denominator
          1 (fixedScale * fixedLogSeriesGuardScale) 0
    in Haskell.Prelude.fromInteger
         (quot series fixedLogSeriesGuardScale)

{-# COMPILE AGDA2HS fixedLogMantissaRaw #-}

fixedLn2ComputeScale : Integer
fixedLn2ComputeScale = integerPowerOfTwo 256

{-# COMPILE AGDA2HS fixedLn2ComputeScale #-}

fixedLn2SeriesLower : Integer
fixedLn2SeriesLower =
  fixedLog1pSeriesScaled (rangeStreamFromList (rangeList 300))
    1 2 1 2 1 fixedLn2ComputeScale 0

{-# COMPILE AGDA2HS fixedLn2SeriesLower #-}

fixedLn2GuardLower : Integer
fixedLn2GuardLower =
  quot fixedLn2SeriesLower (integerPowerOfTwo 128)

{-# COMPILE AGDA2HS fixedLn2GuardLower #-}

fixedLn2Guard : Integer
fixedLn2Guard = fixedLn2GuardLower

{-# COMPILE AGDA2HS fixedLn2Guard #-}

fixedLogPositiveFromLog2 : Integer -> Nat -> Int
fixedLogPositiveFromLog2 raw binaryExponent =
  let exponent = toInteger binaryExponent - 36
      normalized =
        if binaryExponent < 36
        then raw * integerPowerOfTwoSigned (36 - toInteger binaryExponent)
        else quot raw
               (integerPowerOfTwoSigned (toInteger binaryExponent - 36))
      mantissaLog = toInteger (fixedLogMantissaRaw normalized)
      exponentLog =
        quot (exponent * fixedLn2Guard * fixedScale)
             (integerPowerOfTwo 128)
  in Haskell.Prelude.fromInteger (mantissaLog + exponentLog)

fixedLogPositive : Integer -> Int
fixedLogPositive raw =
  if raw <= 0
  then Haskell.Prelude.fromInteger fixedMinInteger
  else fixedLogPositiveFromLog2 raw (integerLog2 raw)

{-# COMPILE AGDA2HS fixedLogPositiveFromLog2 #-}
{-# COMPILE AGDA2HS fixedLogPositive #-}

fixedLog : Int -> Int
fixedLog value =
  if value <= fixedZero
  then Haskell.Prelude.fromInteger fixedMinInteger
  else fixedLogPositive (toInteger value)

{-# COMPILE AGDA2HS fixedLog #-}

fixedLog1pInteger : Int -> Int
fixedLog1pInteger value =
  let argument = fixedScale + toInteger value
  in if argument <= 0
     then Haskell.Prelude.fromInteger fixedMinInteger
     else fixedLogPositive argument

{-# COMPILE AGDA2HS fixedLog1pInteger #-}

{- 
  Pure Agda floor square root over Integer. The initial interval has width
  2^130, hence 130 bisections suffice for every admitted radicand
  (including the Q128 exp2 root ladder, whose radicands are below 2^260).
-}
integerSquareRootFromRange :
  ∀ {@0 count : Nat} → NatRangeStream count →
  Integer -> Integer -> Integer -> Integer
integerSquareRootFromRange NatRangeDone lower _ _ = lower
integerSquareRootFromRange (NatRangeYield remaining) lower upper value =
  if upper - lower <= 1
  then lower
  else
    let middle = quot (lower + upper) 2
    in if middle * middle <= value
       then integerSquareRootFromRange (remaining .force) middle upper value
       else integerSquareRootFromRange (remaining .force) lower middle value

integerSquareRootSearch : Nat -> Integer -> Integer -> Integer -> Integer
integerSquareRootSearch fuel lower upper value =
  integerSquareRootFromRange (rangeStreamFromList (rangeList fuel)) lower upper value

{-# COMPILE AGDA2HS integerSquareRootSearch #-}
{-# COMPILE AGDA2HS integerSquareRootFromRange #-}

fixedIntegerSquareRoot : Integer -> Integer
fixedIntegerSquareRoot value =
  if value <= 0
  then 0
  else integerSquareRootSearch 130 0 (integerPowerOfTwo 130) value

{-# COMPILE AGDA2HS fixedIntegerSquareRoot #-}

{-
  exp(x) = 2^(x/ln 2). Split x/ln 2 into an integer and an 80-bit
  fractional part. The fractional factor is a product of 2^(1/2^k)
  selected by its binary digits. Each root is computed by the local exact
  integerSquareRootSearch at Q128 guard precision.
-}
fixedExp2RootsFromRange :
  ∀ {@0 count : Nat} →
  NatRangeStream count -> Integer -> List Integer
fixedExp2RootsFromRange NatRangeDone _ = []
fixedExp2RootsFromRange (NatRangeYield remaining) previousRoot =
  let root = fixedIntegerSquareRoot
        (previousRoot * fixedLogGuardScale)
  in root ∷
     fixedExp2RootsFromRange (remaining .force) root

{-# COMPILE AGDA2HS fixedExp2RootsFromRange #-}

fixedExp2Roots : List Integer
fixedExp2Roots =
  fixedExp2RootsFromRange (rangeStreamFromList (rangeList 80)) (2 * fixedLogGuardScale)

{-# COMPILE AGDA2HS fixedExp2Roots #-}

fixedExp2FractionFromRoots :
  List Integer -> Integer -> Integer -> Integer -> Integer
fixedExp2FractionFromRoots [] _ _ product = product
fixedExp2FractionFromRoots (root ∷ roots) fraction bitPlace product =
  let bit = mod (quot fraction bitPlace) 2
      nextProduct =
        if bit == 1
        then quot (product * root) fixedLogGuardScale
        else product
  in fixedExp2FractionFromRoots roots fraction
       (quot bitPlace 2) nextProduct

{-# COMPILE AGDA2HS fixedExp2FractionFromRoots #-}

fixedExp : Int -> Int
fixedExp value =
  if value <= fixedRatio (0 - 26) 1
  then fixedZero
  else if value >= fixedRatio 19 1
       then Haskell.Prelude.fromInteger fixedMaxInteger
  else
    let exponentGuard =
          div (toInteger value * fixedLogGuardScale * fixedLogGuardScale)
              (fixedScale * fixedLn2Guard)
        integerPart = div exponentGuard fixedLogGuardScale
        fractionalPart = mod exponentGuard fixedLogGuardScale
        fractionalBits =
          quot fractionalPart (integerPowerOfTwo 48)
        multiplier =
          fixedExp2FractionFromRoots fixedExp2Roots fractionalBits
            (integerPowerOfTwo 79) fixedLogGuardScale
        power =
          integerPowerOfTwoSigned
            (if integerPart < 0 then 0 - integerPart else integerPart)
        raw =
          if integerPart < 0
          then quot (multiplier * fixedScale)
                    (fixedLogGuardScale * power)
          else quot (multiplier * fixedScale * power)
                    fixedLogGuardScale
    in if raw > fixedMaxInteger
       then Haskell.Prelude.fromInteger fixedMaxInteger
       else if raw < 0 then fixedZero
            else Haskell.Prelude.fromInteger raw

{-# COMPILE AGDA2HS fixedExp #-}

fixedSqrtRatio : Int -> Int -> Int
fixedSqrtRatio numerator denominator =
  if numerator <= fixedZero || denominator <= fixedZero
  then fixedZero
  else
    let radicand =
          quot (toInteger numerator * fixedScaleSquared)
               (toInteger denominator)
        maxRadicand = fixedMaxInteger * fixedMaxInteger
        boundedRadicand =
          if radicand > maxRadicand then maxRadicand else radicand
    in Haskell.Prelude.fromInteger
         (fixedIntegerSquareRoot boundedRadicand)

fixedSqrt : Int -> Int
fixedSqrt value = fixedSqrtRatio value fixedOne

{-# COMPILE AGDA2HS fixedSqrtRatio #-}
{-# COMPILE AGDA2HS fixedSqrt #-}




{-
  Q28.36 decoupled L2 update. Retention and learning-rate products remain
  widened until one final quotient; direction carries its full magnitude.
-}
fixedL2RetentionNumerator : Int -> Int -> Integer
fixedL2RetentionNumerator learningRate l2Decay =
  fixedScaleSquared - toInteger learningRate * toInteger l2Decay

fixedL2StepNumerator : Int -> Integer
fixedL2StepNumerator learningRate =
  toInteger learningRate * fixedScale

fixedL2WeightUpdateWithStep :
  Integer -> Integer -> Int -> Int -> Int
fixedL2WeightUpdateWithStep retentionNumerator stepNumerator direction weight =
  let numerator =
        retentionNumerator * toInteger weight -
        stepNumerator * toInteger direction
  in Haskell.Prelude.fromInteger (quot numerator fixedScaleSquared)

fixedL2WeightUpdate :
  Integer -> Int -> Int -> Int -> Int
fixedL2WeightUpdate retentionNumerator learningRate direction weight =
  fixedL2WeightUpdateWithStep retentionNumerator
    (fixedL2StepNumerator learningRate) direction weight

{-# COMPILE AGDA2HS fixedL2RetentionNumerator #-}
{-# COMPILE AGDA2HS fixedL2StepNumerator #-}
{-# COMPILE AGDA2HS fixedL2WeightUpdateWithStep #-}
{-# COMPILE AGDA2HS fixedL2WeightUpdate #-}

fixedL2WeightAscentWithStep :
  Integer -> Integer -> Int -> Int -> Int
fixedL2WeightAscentWithStep retentionNumerator stepNumerator direction weight =
  let numerator =
        retentionNumerator * toInteger weight +
        stepNumerator * toInteger direction
  in Haskell.Prelude.fromInteger (quot numerator fixedScaleSquared)

{-# COMPILE AGDA2HS fixedL2WeightAscentWithStep #-}


{-# COMPILE AGDA2HS fixedScale #-}
{-# COMPILE AGDA2HS fixedScaleSquared #-}
{-# COMPILE AGDA2HS fixedMaxInteger #-}
{-# COMPILE AGDA2HS fixedMinInteger #-}
{-# COMPILE AGDA2HS fixedZero #-}
{-# COMPILE AGDA2HS fixedOne #-}
{-# COMPILE AGDA2HS fixedRatio #-}
{-# COMPILE AGDA2HS fixedMul #-}
{-# COMPILE AGDA2HS fixedDiv #-}
{-# COMPILE AGDA2HS fixedAdd #-}
{-# COMPILE AGDA2HS fixedSub #-}



record AffPair (a b : Set) : Set where
  no-eta-equality; pattern
  constructor MkAffPair
  field
    affFst : a
    affSnd : b

open AffPair public

withAffPair : ∀ {a b c : Set} -> AffPair a b -> (a -> b -> c) -> c
withAffPair (MkAffPair x y) k = k x y

{-# COMPILE AGDA2HS AffPair #-}
{-# COMPILE AGDA2HS withAffPair #-}

{-
  ============================================================================
  SECTION I.A. METATHEORY CORE (SMN + DEPENDENT CHOICE)
  ============================================================================
-}

module Metatheory where

  @0 eqSym : ∀ {a : Set} {x y : a} -> x ≡ y -> y ≡ x
  eqSym refl = refl

  @0 eqTrans : ∀ {a : Set} {x y z : a} -> x ≡ y -> y ≡ z -> x ≡ z
  eqTrans refl q = q

  @0 eqCong : ∀ {a b : Set} (f : a -> b) {x y : a} -> x ≡ y -> f x ≡ f y
  eqCong _ refl = refl

  {-
    BendTT's Rwt: the sole proof-directed equality transport.
    Its refl computation is definitional; it is not a global rewrite rule.
  -}
  @0 bendRwt :
    ∀ {a : Set} (P : a -> Set) {x y : a} ->
      x ≡ y -> P x -> P y
  bendRwt _ refl px = px

  data Depth : Set where
    dZero : Depth
    dSuc  : Depth -> Depth

  @0 dN : Nat -> Depth
  dN zero    = dZero
  dN (suc n) = dSuc (dN n)

  data Ty : Set where
    tInt  : Ty
    tVar  : Depth -> Ty
    tArr  : Ty -> Ty -> Ty
    tProd : Ty -> Ty -> Ty
    tAll  : Ty -> Ty

  data Env : Set where
    nil  : Env
    cons : Ty -> Env -> Env

  lookupTy : Depth -> Env -> Ty
  lookupTy _        nil          = tInt
  lookupTy dZero    (cons h _)   = h
  lookupTy (dSuc n) (cons _ rst) = lookupTy n rst

  El : Depth -> Env -> Ty -> Set
  El dZero     e c           = Int
  El (dSuc d)  e tInt        = Int
  El (dSuc d)  e (tArr a b)  = El d e a -> El d e b
  El (dSuc d)  e (tProd a b) = AffPair (El d e a) (El d e b)
  El (dSuc d)  e (tVar i)    = El d e (lookupTy i e)
  El (dSuc d)  e (tAll body) = (a : Ty) -> El d (cons a e) body

  -- Definitional computation lemmas; no postulated rewrite equations.
  @0 elZero : ∀ e c -> El dZero e c ≡ Int
  elZero e c = refl

  @0 elInt : ∀ d e -> El (dSuc d) e tInt ≡ Int
  elInt d e = refl

  @0 elArr : ∀ d e a b -> El (dSuc d) e (tArr a b) ≡ (El d e a -> El d e b)
  elArr d e a b = refl

  @0 elProd : ∀ d e a b -> El (dSuc d) e (tProd a b) ≡ AffPair (El d e a) (El d e b)
  elProd d e a b = refl

  @0 elVar : ∀ d e i -> El (dSuc d) e (tVar i) ≡ El d e (lookupTy i e)
  elVar d e i = refl

  @0 elAll : ∀ d e body -> El (dSuc d) e (tAll body) ≡ ((a : Ty) -> El d (cons a e) body)
  elAll d e body = refl

  data Bot : Set where

  Not : Set -> Set
  Not p = p -> Bot

  record Exists (dom : Set) (pred : dom -> Set) : Set where
    no-eta-equality
    constructor witness
    field
      val : dom
      prf : pred val

  data StepRes : Set where
    halt    : Nat -> StepRes
    pending : StepRes

  {-
    The only code-level metatheory assumption: a partial evaluator on codes,
    a pairing operation, and the s-m-n specialization equation. Its payload
    is erased from the generated Haskell.
  -}
  record SMNOnCodes : Set where
    no-eta-equality
    constructor mkSMNOnCodes
    field
      codeStep : Nat -> Nat -> Nat -> StepRes
      codeSMN : Nat -> Nat -> Nat
      codePair : Nat -> Nat -> Nat
      codeZero : ∀ e x -> codeStep e x zero ≡ pending
      codeSMNRule :
        ∀ e idx x fuel ->
        codeStep (codeSMN e idx) x (suc fuel) ≡
        codeStep e (codePair idx x) fuel

  postulate
    smnOnCodes : SMNOnCodes

  qStep : Nat -> Nat -> Nat -> StepRes
  qStep = SMNOnCodes.codeStep smnOnCodes

  qSmn : Nat -> Nat -> Nat
  qSmn = SMNOnCodes.codeSMN smnOnCodes

  qPair : Nat -> Nat -> Nat
  qPair = SMNOnCodes.codePair smnOnCodes

  RunsTo : Nat -> Nat -> Nat -> Set
  RunsTo e x v = Exists Nat (λ fuel → qStep e x fuel ≡ halt v)

  qStepZero : ∀ e x -> qStep e x zero ≡ pending
  qStepZero e x = SMNOnCodes.codeZero smnOnCodes e x

  qStepSmnRule :
    ∀ e idx x fuel ->
    qStep (qSmn e idx) x (suc fuel) ≡
    qStep e (qPair idx x) fuel
  qStepSmnRule e idx x fuel =
    SMNOnCodes.codeSMNRule smnOnCodes e idx x fuel

  pending≢halt : ∀ {v} -> pending ≡ halt v -> Bot
  pending≢halt ()

  @0 qStepZeroCannotHalt :
    ∀ e x v -> qStep e x zero ≡ halt v -> Bot
  qStepZeroCannotHalt e x v impossible =
    pending≢halt (eqTrans (eqSym (qStepZero e x)) impossible)

  botElim : ∀ {@0 a : Set} -> Bot -> a
  botElim ()
  qStepSmn :
    ∀ e idx x v ->
    AffPair
      (RunsTo (qSmn e idx) x v ->
       RunsTo e (qPair idx x) v)
      (RunsTo e (qPair idx x) v ->
       RunsTo (qSmn e idx) x v)
  qStepSmn e idx x v = MkAffPair fwd bwd
    where
      eqSymRelevant : ∀ {a : Set} {left right : a} ->
        left ≡ right -> right ≡ left
      eqSymRelevant refl = refl

      eqTransRelevant :
        ∀ {a : Set} {left middle right : a} ->
        left ≡ middle -> middle ≡ right -> left ≡ right
      eqTransRelevant refl next = next

      fwd : RunsTo (qSmn e idx) x v -> RunsTo e (qPair idx x) v
      fwd p with Exists.val p | Exists.prf p
      ... | zero | eq =
        botElim
          (pending≢halt
            (eqTransRelevant
              (eqSymRelevant (qStepZero (qSmn e idx) x)) eq))
      ... | suc k | eq =
        witness k
          (eqTransRelevant
            (eqSymRelevant (qStepSmnRule e idx x k)) eq)

      bwd : RunsTo e (qPair idx x) v -> RunsTo (qSmn e idx) x v
      bwd p =
        witness
          (suc (Exists.val p))
          (eqTransRelevant
            (qStepSmnRule e idx x (Exists.val p))
            (Exists.prf p))

  record CanonicalLearnerSemantics : Set where
    no-eta-equality
    constructor mkCanonicalLearnerSemantics
    field
      semanticsSMN :
        ∀ e idx x v ->
        AffPair
          (RunsTo (qSmn e idx) x v ->
           RunsTo e (qPair idx x) v)
          (RunsTo e (qPair idx x) v ->
           RunsTo (qSmn e idx) x v)

  bellmanSelectAff : Nat -> (Nat -> Int) -> Nat
  bellmanSelectAff zero    _ = zero
  bellmanSelectAff (suc h) f =
    let bestRest = bellmanSelectAff h f
    in if f bestRest < f (suc h) then suc h else bestRest

  data Polarity : Set where
    pos : Polarity
    neg : Polarity

  infixr 7 _⊗_ _⊕_ _&_ _⅋_
  infix  8 ↑_ ↓_ ¬⁺_ ¬⁻_

  data 𝕋 : Polarity -> Set where
    _⊗_       : 𝕋 pos -> 𝕋 pos -> 𝕋 pos
    _⊕_       : 𝕋 pos -> 𝕋 pos -> 𝕋 pos
    _&_       : 𝕋 neg -> 𝕋 neg -> 𝕋 neg
    _⅋_       : 𝕋 neg -> 𝕋 neg -> 𝕋 neg
    𝟙         : 𝕋 pos
    𝟘         : 𝕋 pos
    linTop    : 𝕋 neg
    linBottom : 𝕋 neg
    ↑_        : 𝕋 pos -> 𝕋 neg
    ↓_        : 𝕋 neg -> 𝕋 pos
    ¬⁺_       : 𝕋 pos -> 𝕋 pos
    ¬⁻_       : 𝕋 neg -> 𝕋 neg

  infix 9 ○_ ●_

  data T : Set where
    ○_ : ∀ {p} -> 𝕋 p -> T
    ●_ : ∀ {p} -> 𝕋 p -> T

  infix 5 :-_

  data J : Set where
    :-_ : T -> J
    #   : J

  data Occur : Set where
    ■ : Occur
    □ : Occur

  data SplitOcc : Occur -> Occur -> Occur -> Set where
    spLR : SplitOcc ■ □ ■
    spRL : SplitOcc □ ■ ■
    sp00 : SplitOcc □ □ □

  infixl 6 _∷ᶜ_

  data Ctx : Set where
    ε    : Ctx
    _∷ᶜ_ : Ctx -> (T × Occur) -> Ctx

  allZero : Ctx -> Ctx
  allZero ε              = ε
  allZero (g ∷ᶜ (t , _)) = allZero g ∷ᶜ (t , □)

  data _∋_ : Ctx -> T -> Set where
    zVar : ∀ {g t u} -> (g ∷ᶜ (t , u)) ∋ t
    sVar : ∀ {g t x u} -> g ∋ t -> (g ∷ᶜ (x , u)) ∋ t

  markVar : ∀ {g t} -> g ∋ t -> Ctx
  markVar (zVar {g} {t})    = allZero g ∷ᶜ (t , ■)
  markVar (sVar {x = x} ix) = markVar ix ∷ᶜ (x , □)

  data _⊎_≅_ : Ctx -> Ctx -> Ctx -> Set where
    spNil  : ε ⊎ ε ≅ ε
    spCons : ∀ {g1 g2 g3 t u1 u2 u3} -> g1 ⊎ g2 ≅ g3 -> SplitOcc u1 u2 u3 ->
             (g1 ∷ᶜ (t , u1)) ⊎ (g2 ∷ᶜ (t , u2)) ≅ (g3 ∷ᶜ (t , u3))

  infix 4 _⊢_

  data _⊢_ : Ctx -> J -> Set where
    var        : ∀ {g t} (ix : g ∋ t) -> markVar ix ⊢ :- t
    _·_        : ∀ {g1 g2 g3 p} {a : 𝕋 p} -> g1 ⊢ :- (● a) -> g2 ⊢ :- (○ a) -> g1 ⊎ g2 ≅ g3 -> g3 ⊢ #
    affineDrop : ∀ {g j t} -> g ⊢ j -> (g ∷ᶜ (t , □)) ⊢ j
    ⊢𝟙         : ε ⊢ :- (○ 𝟙)
    ⊢linTop    : ∀ {g} -> g ⊢ :- (● linTop)
    ⊢⊗         : ∀ {g1 g2 g3} {a b : 𝕋 pos} -> g1 ⊢ :- (○ a) -> g2 ⊢ :- (○ b) -> g1 ⊎ g2 ≅ g3 -> g3 ⊢ :- (○ (a ⊗ b))
    ⊢⊕₁        : ∀ {g} {a b : 𝕋 pos} -> g ⊢ :- (○ a) -> g ⊢ :- (○ (a ⊕ b))
    ⊢⊕₂        : ∀ {g} {a b : 𝕋 pos} -> g ⊢ :- (○ b) -> g ⊢ :- (○ (a ⊕ b))
    ⊢&         : ∀ {g} {a b : 𝕋 neg} -> g ⊢ :- (● a) -> g ⊢ :- (● b) -> g ⊢ :- (● (a & b))
    ⊢⅋         : ∀ {g} {a b : 𝕋 neg} -> ((g ∷ᶜ (○ (↓ a) , ■)) ∷ᶜ (○ (↓ b) , ■)) ⊢ # -> g ⊢ :- (● (a ⅋ b))
    ⊢↑         : ∀ {g} {a : 𝕋 pos} -> (g ∷ᶜ (○ a , ■)) ⊢ # -> g ⊢ :- (○ (↑ a))
    ⊢↓         : ∀ {g} {a : 𝕋 neg} -> (g ∷ᶜ (● a , ■)) ⊢ # -> g ⊢ :- (● (↓ a))

  splitZeroL : (g : Ctx) -> allZero g ⊎ g ≅ g
  splitZeroL ε              = spNil
  splitZeroL (g ∷ᶜ (_ , □)) = spCons (splitZeroL g) sp00
  splitZeroL (g ∷ᶜ (_ , ■)) = spCons (splitZeroL g) spRL


  ctxFromOccs : List Occur -> Ctx
  ctxFromOccs [] = ε
  ctxFromOccs (usage ∷ usages) =
    ctxFromOccs usages ∷ᶜ (○ 𝟙 , usage)

  tensorOfOccs : List Occur -> 𝕋 pos
  tensorOfOccs [] = 𝟙
  tensorOfOccs (□ ∷ usages) = tensorOfOccs usages
  tensorOfOccs (■ ∷ usages) = 𝟙 ⊗ tensorOfOccs usages

  synthTensorProof :
    (usages : List Occur) ->
    ctxFromOccs usages ⊢ :- (○ tensorOfOccs usages)
  synthTensorProof [] = ⊢𝟙
  synthTensorProof (□ ∷ usages) = affineDrop (synthTensorProof usages)
  synthTensorProof (■ ∷ usages) =
    ⊢⊗ (var (zVar {g = ctxFromOccs usages} {t = ○ 𝟙} {u = ■}))
       (affineDrop (synthTensorProof usages))
       (spCons (splitZeroL (ctxFromOccs usages)) spLR)

  mkAffCert :
    (usages : List Occur) ->
    Exists (List Occur)
      (λ checked -> ctxFromOccs checked ⊢ :- (○ tensorOfOccs checked))
  mkAffCert usages = witness usages (synthTensorProof usages)


  mutual
    interpPos : 𝕋 pos -> Ty
    interpPos (a ⊗ b) = tProd (interpPos a) (interpPos b)
    interpPos (a ⊕ b) = tProd tInt (tProd (interpPos a) (interpPos b))
    interpPos 𝟙       = tInt
    interpPos 𝟘       = tInt
    interpPos (↓ a)   = interpNeg a
    interpPos (¬⁺ a)  = tArr (interpPos a) tInt

    interpNeg : 𝕋 neg -> Ty
    interpNeg (a & b)   = tProd (interpNeg a) (interpNeg b)
    interpNeg (a ⅋ b)   = tArr (interpNeg a) (interpNeg b)
    interpNeg linTop    = tInt
    interpNeg linBottom = tInt
    interpNeg (↑ a)     = tArr (interpPos a) tInt
    interpNeg (¬⁻ a)    = tArr (interpNeg a) tInt

  interpTy : ∀ {p} -> 𝕋 p -> Ty
  interpTy {pos} a = interpPos a
  interpTy {neg} a = interpNeg a

  interpT : T -> Ty
  interpT (○ a) = interpTy a
  interpT (● a) = interpTy a

  @0 tensorN : Nat -> 𝕋 pos
  tensorN zero    = 𝟙
  tensorN (suc n) = 𝟙 ⊗ tensorN n

  @0 modelLinTy : 𝕋 pos
  modelLinTy = tensorN 17

  @0 modelElTy : Ty
  modelElTy = interpPos modelLinTy

  @0 stepElCode : Ty
  stepElCode = tAll (tArr (tArr (tVar dZero) (tVar dZero)) (tArr modelElTy modelElTy))

  @0 optCtx : Ctx
  @0 optCtx = (ε ∷ᶜ (○ (↓ (↑ 𝟙)) , ■)) ∷ᶜ (● (↑ 𝟙) , □)

  @0 optIx : optCtx ∋ (○ (↓ (↑ 𝟙)))
  @0 optIx = sVar (zVar {g = ε} {t = ○ (↓ (↑ 𝟙))} {u = ■})

  @0 optCert : optCtx ⊢ :- (○ (↓ (↑ 𝟙)))
  optCert = var optIx

open Metatheory public

{-
  Pédrot's CT∃ is proposition-valued, not computational Sigma data.
  --prop gives definitional proof irrelevance; elimination from Squash into
  computational Set data is intentionally unavailable.
-}
data Squash (A : Set) : Prop where
  squash : A -> Squash A

data KleeneTrace : @0 Nat -> @0 Nat -> @0 Nat -> @0 Nat -> Set where
  kleeneTrace : ∀ {@0 program input fuel output} ->
    @0 (qStep program input fuel ≡ halt output) ->
    KleeneTrace program input fuel output

kleeneTraceFromStep :
  ∀ {program input fuel output} ->
  qStep program input fuel ≡ halt output ->
  KleeneTrace program input fuel output
kleeneTraceFromStep proof = kleeneTrace proof

{-
  CT is proposition-valued: both the program witness and each
  per-input fuel witness live beneath truncation. No computational Sigma
  witness is exposed by the CT interface.
-}
CT : (Nat -> Nat) -> Prop
CT f =
  Squash
    (Σ Nat
      (λ program ->
        (n : Nat) ->
        Σ Nat
          (λ fuel -> KleeneTrace program n fuel (f n))))

{-
  The MLTT term grammar mirrors Pédrot's one-universe fragment, including
  the three quotation primitives. Binders use de Bruijn indices.
-}
data MLTTSort : Set where
  mlSet : MLTTSort

data MLTTTerm : Set where
  mlRel       : Nat -> MLTTTerm
  mlSort      : MLTTSort -> MLTTTerm
  mlProd      : MLTTTerm -> MLTTTerm -> MLTTTerm
  mlLambda    : MLTTTerm -> MLTTTerm -> MLTTTerm
  mlApp       : MLTTTerm -> MLTTTerm -> MLTTTerm
  mlNatTy     : MLTTTerm
  mlZero      : MLTTTerm
  mlSucc      : MLTTTerm -> MLTTTerm
  mlNatElim   : MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm
  mlEmptyTy   : MLTTTerm
  mlEmptyElim : MLTTTerm -> MLTTTerm -> MLTTTerm
  mlSigma     : MLTTTerm -> MLTTTerm -> MLTTTerm
  mlPair      : MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm
  mlFst       : MLTTTerm -> MLTTTerm
  mlSnd       : MLTTTerm -> MLTTTerm
  mlId        : MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm
  mlRefl      : MLTTTerm -> MLTTTerm -> MLTTTerm
  mlIdElim    : MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm
  mlQuote     : MLTTTerm -> MLTTTerm
  mlStep      : MLTTTerm -> MLTTTerm -> MLTTTerm
  mlReflect   : MLTTTerm -> MLTTTerm -> MLTTTerm

mlUpRen : (Nat -> Nat) -> Nat -> Nat
mlUpRen rho zero = zero
mlUpRen rho (suc n) = suc (rho n)

mutual
  mlRename : (Nat -> Nat) -> MLTTTerm -> MLTTTerm
  mlRename rho (mlRel n) = mlRel (rho n)
  mlRename rho (mlSort s) = mlSort s
  mlRename rho (mlProd a b) =
    mlProd (mlRename rho a) (mlRename (mlUpRen rho) b)
  mlRename rho (mlLambda a t) =
    mlLambda (mlRename rho a) (mlRename (mlUpRen rho) t)
  mlRename rho (mlApp f x) = mlApp (mlRename rho f) (mlRename rho x)
  mlRename rho mlNatTy = mlNatTy
  mlRename rho mlZero = mlZero
  mlRename rho (mlSucc n) = mlSucc (mlRename rho n)
  mlRename rho (mlNatElim p z s n) =
    mlNatElim (mlRename (mlUpRen rho) p)
      (mlRename rho z) (mlRename rho s) (mlRename rho n)
  mlRename rho mlEmptyTy = mlEmptyTy
  mlRename rho (mlEmptyElim p e) =
    mlEmptyElim (mlRename (mlUpRen rho) p) (mlRename rho e)
  mlRename rho (mlSigma a b) =
    mlSigma (mlRename rho a) (mlRename (mlUpRen rho) b)
  mlRename rho (mlPair a b x y) =
    mlPair (mlRename rho a) (mlRename (mlUpRen rho) b)
      (mlRename rho x) (mlRename rho y)
  mlRename rho (mlFst p) = mlFst (mlRename rho p)
  mlRename rho (mlSnd p) = mlSnd (mlRename rho p)
  mlRename rho (mlId a x y) =
    mlId (mlRename rho a) (mlRename rho x) (mlRename rho y)
  mlRename rho (mlRefl a x) = mlRefl (mlRename rho a) (mlRename rho x)
  mlRename rho (mlIdElim a x p hr y e) =
    mlIdElim (mlRename rho a) (mlRename rho x)
      (mlRename (mlUpRen (mlUpRen rho)) p)
      (mlRename rho hr) (mlRename rho y) (mlRename rho e)
  mlRename rho (mlQuote t) = mlQuote (mlRename rho t)
  mlRename rho (mlStep t u) = mlStep (mlRename rho t) (mlRename rho u)
  mlRename rho (mlReflect t u) = mlReflect (mlRename rho t) (mlRename rho u)

mlShift : MLTTTerm -> MLTTTerm
mlShift = mlRename suc

-- Pédrot's closedness convention ignores lambda annotations and pair types.
mlClosedn : Nat -> MLTTTerm -> Bool
mlClosedn depth (mlRel index) = natLeBool (suc index) depth
mlClosedn depth (mlSort _) = True
mlClosedn depth (mlProd a b) =
  mlClosedn depth a && mlClosedn (suc depth) b
mlClosedn depth (mlLambda _ body) = mlClosedn (suc depth) body
mlClosedn depth (mlApp f x) = mlClosedn depth f && mlClosedn depth x
mlClosedn depth mlNatTy = True
mlClosedn depth mlZero = True
mlClosedn depth (mlSucc n) = mlClosedn depth n
mlClosedn depth (mlNatElim p z s n) =
  mlClosedn (suc depth) p && mlClosedn depth z &&
  mlClosedn depth s && mlClosedn depth n
mlClosedn depth mlEmptyTy = True
mlClosedn depth (mlEmptyElim p e) =
  mlClosedn (suc depth) p && mlClosedn depth e
mlClosedn depth (mlSigma a b) =
  mlClosedn depth a && mlClosedn (suc depth) b
mlClosedn depth (mlPair _ _ x y) =
  mlClosedn depth x && mlClosedn depth y
mlClosedn depth (mlFst p) = mlClosedn depth p
mlClosedn depth (mlSnd p) = mlClosedn depth p
mlClosedn depth (mlId a x y) =
  mlClosedn depth a && mlClosedn depth x && mlClosedn depth y
mlClosedn depth (mlRefl a x) = mlClosedn depth a && mlClosedn depth x
mlClosedn depth (mlIdElim a x p hr y e) =
  mlClosedn depth a && mlClosedn depth x &&
  mlClosedn (suc (suc depth)) p &&
  mlClosedn depth hr && mlClosedn depth y && mlClosedn depth e
mlClosedn depth (mlQuote t) = mlClosedn depth t
mlClosedn depth (mlStep t u) = mlClosedn depth t && mlClosedn depth u
mlClosedn depth (mlReflect t u) = mlClosedn depth t && mlClosedn depth u

-- Deep normal/neutral test, structurally matching Pédrot's dnf/dne grammar.
mlIsNf : Bool -> MLTTTerm -> Bool
mlIsNf neutral (mlRel _) = True
mlIsNf neutral (mlSort _) = not neutral
mlIsNf neutral (mlProd a b) =
  not neutral && mlIsNf False a && mlIsNf False b
mlIsNf neutral (mlLambda _ body) = not neutral && mlIsNf False body
mlIsNf neutral (mlApp f x) = mlIsNf True f && mlIsNf False x
mlIsNf neutral mlNatTy = not neutral
mlIsNf neutral mlZero = not neutral
mlIsNf neutral (mlSucc n) = not neutral && mlIsNf False n
mlIsNf neutral (mlNatElim p z s n) =
  not neutral && mlIsNf False p && mlIsNf False z &&
  mlIsNf False s && mlIsNf True n
mlIsNf neutral mlEmptyTy = not neutral
mlIsNf neutral (mlEmptyElim p e) =
  not neutral && mlIsNf False p && mlIsNf True e
mlIsNf neutral (mlSigma a b) =
  not neutral && mlIsNf False a && mlIsNf False b
mlIsNf neutral (mlPair _ _ x y) =
  not neutral && mlIsNf False x && mlIsNf False y
mlIsNf neutral (mlFst p) = mlIsNf True p
mlIsNf neutral (mlSnd p) = mlIsNf True p
mlIsNf neutral (mlId a x y) =
  not neutral && mlIsNf False a && mlIsNf False x && mlIsNf False y
mlIsNf neutral (mlRefl a x) =
  not neutral && mlIsNf False a && mlIsNf False x
mlIsNf neutral (mlIdElim a x p hr y e) =
  not neutral && mlIsNf False a && mlIsNf False x &&
  mlIsNf False p && mlIsNf False hr && mlIsNf False y && mlIsNf True e
mlIsNf neutral (mlQuote t) =
  mlIsNf False t && not (mlClosedn zero t)
mlIsNf neutral (mlStep t u) =
  mlIsNf False t && mlIsNf False u &&
  (not (mlClosedn zero t) || not (mlClosedn zero u))
mlIsNf neutral (mlReflect t u) =
  mlIsNf False t && mlIsNf False u &&
  (not (mlClosedn zero t) || not (mlClosedn zero u))

mlPairCode : Nat -> Nat -> Nat
mlPairCode a b =
  let diagonal = a + b
  in diagonal * suc diagonal + b + b

mlCode1 : Nat -> Nat -> Nat
mlCode1 tag a = mlPairCode tag a

mlCode2 : Nat -> Nat -> Nat -> Nat
mlCode2 tag a b = mlPairCode tag (mlPairCode a b)

mlCode3 : Nat -> Nat -> Nat -> Nat -> Nat
mlCode3 tag a b c = mlPairCode tag (mlPairCode a (mlPairCode b c))

mlCode4 : Nat -> Nat -> Nat -> Nat -> Nat -> Nat
mlCode4 tag a b c d =
  mlPairCode tag (mlPairCode a (mlPairCode b (mlPairCode c d)))

mlCode6 : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat
mlCode6 tag a b c d e f =
  mlPairCode tag
    (mlPairCode a (mlPairCode b (mlPairCode c
      (mlPairCode d (mlPairCode e f)))))

mlEncode : MLTTTerm -> Nat
mlEncode (mlRel n) = mlCode1 0 n
mlEncode (mlSort mlSet) = mlCode1 1 0
mlEncode (mlProd a b) = mlCode2 2 (mlEncode a) (mlEncode b)
mlEncode (mlLambda a t) = mlCode2 3 (mlEncode a) (mlEncode t)
mlEncode (mlApp f x) = mlCode2 4 (mlEncode f) (mlEncode x)
mlEncode mlNatTy = mlCode1 5 0
mlEncode mlZero = mlCode1 6 0
mlEncode (mlSucc n) = mlCode1 7 (mlEncode n)
mlEncode (mlNatElim p z s n) =
  mlCode4 8 (mlEncode p) (mlEncode z) (mlEncode s) (mlEncode n)
mlEncode mlEmptyTy = mlCode1 9 0
mlEncode (mlEmptyElim p e) = mlCode2 10 (mlEncode p) (mlEncode e)
mlEncode (mlSigma a b) = mlCode2 11 (mlEncode a) (mlEncode b)
mlEncode (mlPair a b x y) =
  mlCode4 12 (mlEncode a) (mlEncode b) (mlEncode x) (mlEncode y)
mlEncode (mlFst p) = mlCode1 13 (mlEncode p)
mlEncode (mlSnd p) = mlCode1 14 (mlEncode p)
mlEncode (mlId a x y) =
  mlCode3 15 (mlEncode a) (mlEncode x) (mlEncode y)
mlEncode (mlRefl a x) = mlCode2 16 (mlEncode a) (mlEncode x)
mlEncode (mlIdElim a x p hr y e) =
  mlCode6 17 (mlEncode a) (mlEncode x) (mlEncode p)
    (mlEncode hr) (mlEncode y) (mlEncode e)
mlEncode (mlQuote t) = mlCode1 18 (mlEncode t)
mlEncode (mlStep t u) = mlCode2 19 (mlEncode t) (mlEncode u)
mlEncode (mlReflect t u) = mlCode2 20 (mlEncode t) (mlEncode u)

mlNumeral : Nat -> MLTTTerm
mlNumeral zero = mlZero
mlNumeral (suc n) = mlSucc (mlNumeral n)

data MLTTNatView : Set where
  mlNotNumeral : MLTTNatView
  mlNumeralValue : Nat -> MLTTNatView

mlViewNat : MLTTTerm -> MLTTNatView
mlViewNat mlZero = mlNumeralValue zero
mlViewNat (mlSucc n) with mlViewNat n
... | mlNumeralValue k = mlNumeralValue (suc k)
... | mlNotNumeral = mlNotNumeral
mlViewNat _ = mlNotNumeral

{-
  Erase type annotations before assigning object-language codes.
  Pédrot's full erase also contracts eta-expanded functions and pairs. This
  local fragment canonicalizes annotations; it does not claim eta contraction.
-}
mlErase : MLTTTerm -> MLTTTerm
mlErase (mlRel n) = mlRel n
mlErase (mlSort s) = mlSort s
mlErase (mlProd a b) = mlProd (mlErase a) (mlErase b)
mlErase (mlLambda _ body) = mlLambda (mlSort mlSet) (mlErase body)
mlErase (mlApp f x) = mlApp (mlErase f) (mlErase x)
mlErase mlNatTy = mlNatTy
mlErase mlZero = mlZero
mlErase (mlSucc n) = mlSucc (mlErase n)
mlErase (mlNatElim p z s n) =
  mlNatElim (mlErase p) (mlErase z) (mlErase s) (mlErase n)
mlErase mlEmptyTy = mlEmptyTy
mlErase (mlEmptyElim p e) = mlEmptyElim (mlErase p) (mlErase e)
mlErase (mlSigma a b) = mlSigma (mlErase a) (mlErase b)
mlErase (mlPair _ _ x y) =
  mlPair (mlSort mlSet) (mlSort mlSet) (mlErase x) (mlErase y)
mlErase (mlFst p) = mlFst (mlErase p)
mlErase (mlSnd p) = mlSnd (mlErase p)
mlErase (mlId a x y) = mlId (mlErase a) (mlErase x) (mlErase y)
mlErase (mlRefl a x) = mlRefl (mlErase a) (mlErase x)
mlErase (mlIdElim a x p hr y e) =
  mlIdElim (mlErase a) (mlErase x) (mlErase p)
    (mlErase hr) (mlErase y) (mlErase e)
mlErase (mlQuote t) = mlQuote (mlErase t)
mlErase (mlStep t u) = mlStep (mlErase t) (mlErase u)
mlErase (mlReflect t u) = mlReflect (mlErase t) (mlErase u)

mlQuoteKernel : MLTTTerm -> MLTTTerm
mlQuoteKernel t with mlClosedn zero t | mlIsNf False t
... | True | True = mlNumeral (mlEncode (mlErase t))
... | _ | _ = mlQuote t

mlQuoteClosedDnfRule :
  (t : MLTTTerm) ->
  mlClosedn zero t ≡ True ->
  mlIsNf False t ≡ True ->
  mlQuoteKernel t ≡ mlNumeral (mlEncode (mlErase t))
mlQuoteClosedDnfRule t closed normal rewrite closed | normal = refl

mlQuoteOpenStuck :
  mlQuoteKernel (mlRel zero) ≡ mlQuote (mlRel zero)
mlQuoteOpenStuck = refl

mlQuoteRedexStuck :
  mlQuoteKernel (mlApp (mlLambda mlNatTy (mlRel zero)) mlZero) ≡
  mlQuote (mlApp (mlLambda mlNatTy (mlRel zero)) mlZero)
mlQuoteRedexStuck = refl

mlQuoteErasesLambdaAnnotation :
  mlQuoteKernel (mlLambda mlNatTy (mlRel zero)) ≡
  mlQuoteKernel (mlLambda (mlSort mlSet) (mlRel zero))
mlQuoteErasesLambdaAnnotation = refl

mlQuoteErasesPairAnnotations :
  mlQuoteKernel (mlPair mlNatTy mlNatTy mlZero mlZero) ≡
  mlQuoteKernel (mlPair (mlSort mlSet) (mlSort mlSet) mlZero mlZero)
mlQuoteErasesPairAnnotations = refl

record MLTTKleeneRun (program input : Nat) : Set where
  no-eta-equality
  constructor mkMLTTKleeneRun
  field
    mlRunFuel : Nat
    mlRunOutput : Nat
    @0 mlRunEvidence : KleeneTrace program input mlRunFuel mlRunOutput

data MLTTOption (A : Set) : Set where
  mlNone : MLTTOption A
  mlSome : A -> MLTTOption A

{-
  Search fuel in increasing order. The returned trace therefore has least
  fuel among all terminating runs visible within the supplied bound.
-}
mlFindKleeneRun :
  (program input bound : Nat) -> MLTTOption (MLTTKleeneRun program input)
mlFindKleeneRun program input zero = mlNone
-- The evaluator's zero-fuel equation makes the first positive bound empty.
mlFindKleeneRun program input (suc zero) = mlNone
mlFindKleeneRun program input (suc (suc bound))
  with mlFindKleeneRun program input (suc bound)
... | mlSome run = mlSome run
... | mlNone with qStep program input (suc bound) in stepEq
...   | pending = mlNone
...   | halt output =
  mlSome
    (mkMLTTKleeneRun
      (suc bound) output (kleeneTraceFromStep stepEq))

mlNoRunBeforeFirstStep :
  (program input : Nat) ->
  mlFindKleeneRun program input (suc zero) ≡ mlNone
mlNoRunBeforeFirstStep program input = refl

mlPartialNatType : MLTTTerm
mlPartialNatType = mlProd mlNatTy (mlShift mlNatTy)

mlTAnd : MLTTTerm -> MLTTTerm -> MLTTTerm
mlTAnd a b = mlSigma a (mlShift b)

mlIsValue : MLTTTerm -> MLTTTerm -> MLTTTerm
mlIsValue partial value = mlId mlNatTy partial (mlSucc value)

mlIsNil : MLTTTerm -> MLTTTerm
mlIsNil partial = mlId mlNatTy partial mlZero

mlShiftPartial : MLTTTerm -> MLTTTerm
mlShiftPartial partial =
  mlLambda mlNatTy
    (mlApp (mlShift partial) (mlSucc (mlRel zero)))

-- Object-language T(p,n,k,v), represented in the dependent MLTT syntax.
mlKleeneEvalType : MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm
mlKleeneEvalType partial fuel value =
  mlApp
    (mlNatElim
      (mlProd mlPartialNatType (mlShift (mlSort mlSet)))
      (mlLambda mlPartialNatType
        (mlIsValue (mlApp (mlRel zero) mlZero) (mlShift value)))
      (mlLambda mlNatTy
        (mlLambda (mlProd mlPartialNatType (mlShift (mlSort mlSet)))
          (mlLambda mlPartialNatType
            (mlTAnd
              (mlIsNil (mlApp (mlRel zero) mlZero))
              (mlApp (mlRel (suc zero))
                (mlShiftPartial (mlRel zero)))))))
      fuel)
    partial

mlQEvalType : Nat -> Nat -> MLTTTerm
mlQEvalType zero value =
  mlId mlNatTy (mlSucc (mlNumeral value)) (mlSucc (mlNumeral value))
mlQEvalType (suc fuel) value =
  mlTAnd (mlId mlNatTy mlZero mlZero) (mlQEvalType fuel value)

-- Canonical MLTT proof term for qStep's nil^k · succ(value) trace.
mlQEvalTerm : Nat -> Nat -> MLTTTerm
mlQEvalTerm zero value =
  mlRefl mlNatTy (mlSucc (mlNumeral value))
mlQEvalTerm (suc fuel) value =
  mlPair (mlId mlNatTy mlZero mlZero) (mlQEvalType fuel value)
    (mlRefl mlNatTy mlZero) (mlQEvalTerm fuel value)

mlStepReady : MLTTTerm -> MLTTTerm -> Bool
mlStepReady program input =
  mlClosedn zero program && mlIsNf False program &&
  mlClosedn zero input && mlIsNf False input

{-
  The step primitive reduces to the first visible halting fuel, or remains
  neutral when inputs are open/non-normal or the bounded search finds none.
-}
mlStepKernelSearch : MLTTTerm -> MLTTTerm -> Nat -> Nat -> MLTTTerm
mlStepKernelSearch program input n bound
  with mlFindKleeneRun (mlEncode (mlErase program)) n bound
... | mlSome run = mlNumeral (MLTTKleeneRun.mlRunFuel run)
... | mlNone = mlStep program input

mlStepKernel : MLTTTerm -> MLTTTerm -> Nat -> MLTTTerm
mlStepKernel program input bound
  with mlStepReady program input | mlViewNat input
... | True | mlNumeralValue n =
  mlStepKernelSearch program input n bound
... | _ | _ = mlStep program input

{-
  reflect returns the canonical MLTT trace term for the same first halting
  run that step reports. mlQEvalTerm is the syntax-level trace certificate.
-}
mlReflectKernelSearch : MLTTTerm -> MLTTTerm -> Nat -> Nat -> MLTTTerm
mlReflectKernelSearch program input n bound
  with mlFindKleeneRun (mlEncode (mlErase program)) n bound
... | mlSome run = mlQEvalTerm (MLTTKleeneRun.mlRunFuel run) (MLTTKleeneRun.mlRunOutput run)
... | mlNone = mlReflect program input

mlReflectKernel : MLTTTerm -> MLTTTerm -> Nat -> MLTTTerm
mlReflectKernel program input bound
  with mlStepReady program input | mlViewNat input
... | True | mlNumeralValue n =
  mlReflectKernelSearch program input n bound
... | _ | _ = mlReflect program input

record MLTTProgramRealizes (program : MLTTTerm) (f : Nat -> Nat) : Set where
  no-eta-equality
  field
    mlProgramClosed : mlClosedn zero program ≡ True
    mlProgramDnf : mlIsNf False program ≡ True
    @0 mlProgramRuns :
      (n : Nat) ->
      Σ Nat (λ fuel -> KleeneTrace (mlEncode (mlErase program)) n fuel (f n))

@0 mlttProgramCT :
  (program : MLTTTerm) (f : Nat -> Nat) ->
  MLTTProgramRealizes program f -> CT f
mlttProgramCT program f realizes =
  squash
    (Haskell.Extra.Sigma._,_ (mlEncode (mlErase program))
      (λ n -> MLTTProgramRealizes.mlProgramRuns realizes n))

{-
  The sole dependent-choice combinator is the Nat-specialized form of
  TypeTopology's InfinitePigeon.Choice.DDC. TypeTopology uses its own
  MLTT natural numbers and equality; this specialization preserves the DDC
  construction while using this module's builtin Nat, equality, and Exists.
  No general AC, countable-AC, homogeneous-DC, or duplicate induction helper
  is needed by this development.
-}
ddcNat : ∀ {X : Nat -> Set} (r : ∀ n -> X n -> X (suc n) -> Set) (x0 : X zero) ->
         (∀ n (x : X n) -> Exists (X (suc n)) (\ y -> r n x y)) ->
         Exists (∀ n -> X n)
           (\ seqFn -> AffPair (seqFn zero ≡ x0)
             (∀ n -> r n (seqFn n) (seqFn (suc n))))
ddcNat {X} r x0 step = witness seqFn (MkAffPair refl prfStep)
  where
    seqFn : ∀ n -> X n
    seqFn zero    = x0
    seqFn (suc n) = Exists.val (step n (seqFn n))

    prfStep : ∀ n -> r n (seqFn n) (seqFn (suc n))
    prfStep n = Exists.prf (step n (seqFn n))

open CanonicalLearnerSemantics public

canonicalLearnerSemantics : CanonicalLearnerSemantics
canonicalLearnerSemantics =
  mkCanonicalLearnerSemantics qStepSmn


@0 split2Spec :
  ∀ {@0 a b : Set}
    (duplicate : a -> a × a) ->
    (∀ x -> duplicate x ≡ (x , x)) ->
    (x : a) -> (k : a -> a -> b) ->
    split2 duplicate x k ≡ k x x
split2Spec duplicate duplicateSpec x k =
  bendRwt (λ p -> withPair p k ≡ k x x)
    (eqSym (duplicateSpec x)) refl





{-
  ============================================================================
  SECTION II. PHILOX4X32-10

  Pure Agda specification of Random123 Philox4x32-10. Each 32-bit lane is
  carried by Agda2HS-supported Word; the lane invariant is maintained by
  word32. XOR and high/low multiplication are defined in Agda, without
  foreign Haskell helper definitions.
  The 128-bit counter is addressed directly; RandomGen.split is not involved.
  ============================================================================
-}

-- Lane wrapping and lane reading go through the trusted Integral and
-- Num class methods only; the plain base-library converters they replace
-- have no Haskell counterparts.
word32 : Integer -> Word
word32 value = fromInteger (mod value 4294967296)

word32Nat : Word -> Integer
word32Nat value = toInteger value

-- Counter-lane pair indexing is arithmetic on Nat, not a bitwise primitive.
word32Half : Nat -> Nat
word32Half value = div value 2

word32Odd : Nat -> Bool
word32Odd value = mod value 2 == 1

{-# COMPILE AGDA2HS word32Nat #-}
{-# COMPILE AGDA2HS word32Half #-}
{-# COMPILE AGDA2HS word32Odd #-}

xorWord32 : Word -> Word -> Word
xorWord32 = wordBitwise BitXorOp 32

philoxMulHiLo32 : Word -> Word -> Word × Word
philoxMulHiLo32 left right =
  let product = word32Nat left * word32Nat right
      (high , low) = divMod product 4294967296
  in (word32 high , word32 low)

philoxRound32 :
  Word -> Word -> Integer ->
  Word × (Word × (Word × Word)) ->
  Word × (Word × (Word × Word))
philoxRound32 key0 key1 round (c0 , (c1 , (c2 , c3))) =
  split2 dupInteger round (\ round0 round1 ->
    let roundKey0 = word32 (word32Nat key0 + 2654435769 * round0)
        roundKey1 = word32 (word32Nat key1 + 3144134277 * round1)
    in case philoxMulHiLo32 c0 (word32 3528531795) of λ where
      (hi0 , lo0) →
        case philoxMulHiLo32 c2 (word32 3449720151) of λ where
          (hi1 , lo1) →
            (xorWord32 (xorWord32 hi1 c1) roundKey0 ,
             (lo1 ,
               (xorWord32 (xorWord32 hi0 c3) roundKey1 , lo0))))

-- Philox4x32-10 has a fixed ten-round schedule; compose rounds directly.
philoxRounds10 :
  Word -> Word -> Word × (Word × (Word × Word)) ->
  Word × (Word × (Word × Word))
philoxRounds10 key0 key1 counter =
  philoxRound32 key0 key1 9
    (philoxRound32 key0 key1 8
      (philoxRound32 key0 key1 7
        (philoxRound32 key0 key1 6
          (philoxRound32 key0 key1 5
            (philoxRound32 key0 key1 4
              (philoxRound32 key0 key1 3
                (philoxRound32 key0 key1 2
                  (philoxRound32 key0 key1 1
                    (philoxRound32 key0 key1 0 counter)))))))))

philox4x32Core :
  Word -> Word -> Word -> Word -> Word -> Word ->
  Word × (Word × (Word × Word))
philox4x32Core key0 key1 c0 c1 c2 c3 =
  philoxRounds10
    (word32 (word32Nat key0))
    (word32 (word32Nat key1))
    (word32 (word32Nat c0) ,
      (word32 (word32Nat c1) ,
        (word32 (word32Nat c2) , word32 (word32Nat c3))))

{-# COMPILE AGDA2HS word32 #-}
{-# COMPILE AGDA2HS xorWord32 #-}
{-# COMPILE AGDA2HS philoxMulHiLo32 #-}
{-# COMPILE AGDA2HS philoxRound32 #-}
{-# COMPILE AGDA2HS philoxRounds10 #-}
{-# COMPILE AGDA2HS philox4x32Core #-}

intToWord32 : Int -> Word
intToWord32 value = word32 (toInteger value)

{-# COMPILE AGDA2HS intToWord32 #-}

philoxWord32ToInt : Word -> Int
philoxWord32ToInt value =
  Haskell.Prelude.fromInteger (toInteger (word32Nat value))

philoxWordsToInt :
  Word × (Word × (Word × Word)) ->
  Int × (Int × (Int × Int))
philoxWordsToInt (w0 , (w1 , (w2 , w3))) =
  (philoxWord32ToInt w0 ,
    (philoxWord32ToInt w1 ,
      (philoxWord32ToInt w2 , philoxWord32ToInt w3)))

philox4x32Ten :
  Int -> Int -> Nat -> Nat -> Nat -> Nat ->
  Int × (Int × (Int × Int))
philox4x32Ten key0 key1 c0 c1 c2 c3 =
  philoxWordsToInt
    (philox4x32Core
      (intToWord32 key0) (intToWord32 key1)
      (word32 (toInteger c0)) (word32 (toInteger c1))
      (word32 (toInteger c2)) (word32 (toInteger c3)))

{-# COMPILE AGDA2HS philoxWord32ToInt #-}
{-# COMPILE AGDA2HS philoxWordsToInt #-}
{-# COMPILE AGDA2HS philox4x32Ten #-}

{-
  ============================================================================
  SECTION III. CENTRALIZED LEARNER HYPERPARAMETERS

  Seven Q28.36 scalar settings live in one record and travel together through
  learner transitions. Field order is shared by MkHyper and withHyper.
  ============================================================================
-}

record Hyper : Set where
  no-eta-equality; pattern
  constructor MkHyper
  field
    gamma actorLambda criticLambda tau learningRate l2Decay noiseScale : Int
open Hyper public

withHyper :
  ∀ {a : Set} -> Hyper ->
  (Int -> Int -> Int -> Int -> Int -> Int -> Int -> a) -> a
withHyper (MkHyper gm actorDecay criticDecay temperature lr wd sigma) k =
  k gm actorDecay criticDecay temperature lr wd sigma

{-# COMPILE AGDA2HS Hyper #-}
{-# COMPILE AGDA2HS withHyper #-}

champHyper : Hyper
champHyper = MkHyper (fixedRatio 199 200)
  (fixedRatio 9 10) (fixedRatio 9 10) (fixedRatio 10 1)
  (fixedRatio 1 1000) (fixedRatio 5 10000)
  (fixedRatio 1 1000)

{-# COMPILE AGDA2HS champHyper #-}


{-
  ============================================================================
  SECTION IV. RNN LEARNER + DIRECT REVERSE-TIME DIFFERENTIATION
  ============================================================================
-}

{-
  Machine Int is used for signed keys/seeds. Nat carries nonnegative counters,
  lengths and action indices. Continuous model quantities use Q28.36 Prelude Int.
  Every transcendental kernel remains Q28.36 Int; Integer is used only for
  wide intermediates and endpoint-safe narrowing.
-}

{-
  The first Philox lane is uniform on [0,1); its centered form is uniform
  on [-1,1). Conversion to Int is exact for all 32-bit lane values.
  Q28.36 maps each 32-bit Philox lane to raw fixed-point by multiplying
  its 32-bit uniform-grid coordinate by 16: w/2^32 has raw 16w, and the
  centered coordinate 2w/2^32 - 1 has raw 16(2w - 2^32).
-}
natToFixed : Nat -> Int
natToFixed value =
  Haskell.Prelude.fromInteger
    (toInteger value * fixedScale)
{-# COMPILE AGDA2HS natToFixed #-}

philoxWord32UnitFixed : Word -> Int
philoxWord32UnitFixed value =
  Haskell.Prelude.fromInteger (16 * toInteger (word32Nat value))

philoxWord32CenteredFixed : Word -> Int
philoxWord32CenteredFixed value =
  Haskell.Prelude.fromInteger
    (16 * (2 * toInteger (word32Nat value) - 4294967296))

antitheticCenteredFixed : Int -> Int
antitheticCenteredFixed value = fixedSub (fixedSub fixedZero value) 32

philoxFirstWord : Word × (Word × (Word × Word)) -> Word
philoxFirstWord (first , _) = first

philoxSecondWord : Word × (Word × (Word × Word)) -> Word
philoxSecondWord (_ , (second , _)) = second

philoxThirdWord : Word × (Word × (Word × Word)) -> Word
philoxThirdWord (_ , (_ , (third , _))) = third

philoxFourthWord : Word × (Word × (Word × Word)) -> Word
philoxFourthWord (_ , (_ , (_ , fourth))) = fourth

{-# COMPILE AGDA2HS philoxThirdWord #-}
{-# COMPILE AGDA2HS philoxFourthWord #-}

philoxFirstUnit :
  Int -> Int -> Nat -> Nat -> Nat -> Nat -> Int
philoxFirstUnit key0 key1 episode stepIndex site block =
  philoxWord32UnitFixed
    (philoxFirstWord
      (philox4x32Core
        (intToWord32 key0) (intToWord32 key1)
        (word32 (toInteger episode)) (word32 (toInteger stepIndex))
        (word32 (toInteger site)) (word32 (toInteger block))))

philoxFirstCentered :
  Int -> Int -> Nat -> Nat -> Nat -> Nat -> Int
philoxFirstCentered key0 key1 episode stepIndex site block =
  philoxWord32CenteredFixed
    (philoxFirstWord
      (philox4x32Core
        (intToWord32 key0) (intToWord32 key1)
        (word32 (toInteger episode)) (word32 (toInteger stepIndex))
        (word32 (toInteger site)) (word32 (toInteger block))))


{-# COMPILE AGDA2HS philoxWord32UnitFixed #-}
{-# COMPILE AGDA2HS philoxWord32CenteredFixed #-}
{-# COMPILE AGDA2HS antitheticCenteredFixed #-}
{-# COMPILE AGDA2HS philoxFirstWord #-}
{-# COMPILE AGDA2HS philoxSecondWord #-}
{-# COMPILE AGDA2HS philoxFirstUnit #-}
{-# COMPILE AGDA2HS philoxFirstCentered #-}




absAff : Int -> Int
absAff value =
  if value < fixedZero then fixedSub fixedZero value else value

minFixed : Int -> Int -> Int
minFixed left right = if left < right then left else right

maxFixed : Int -> Int -> Int
maxFixed left right = if left < right then right else left

appendList : List a -> List a -> List a
appendList [] ys = ys
appendList (x ∷ xs) ys = x ∷ appendList xs ys

listSumFixed : List Int -> Int
listSumFixed [] = fixedZero
listSumFixed (x ∷ xs) = fixedAdd x (listSumFixed xs)

-- Convert the Natural cursor once; Integer decrement is total and exact.
listAtFixedFrom : Integer -> Int -> List Int -> Int
listAtFixedFrom _ fallback [] = fallback
listAtFixedFrom index fallback (value ∷ values) =
  if index == 0 then value
  else listAtFixedFrom (index - 1) fallback values

listAtFixed : Nat -> Int -> List Int -> Int
listAtFixed index fallback values =
  listAtFixedFrom (toInteger index) fallback values

{-# COMPILE AGDA2HS absAff #-}
{-# COMPILE AGDA2HS minFixed #-}
{-# COMPILE AGDA2HS maxFixed #-}
{-# COMPILE AGDA2HS appendList #-}
{-# COMPILE AGDA2HS listSumFixed #-}
{-# COMPILE AGDA2HS listAtFixedFrom #-}
{-# COMPILE AGDA2HS listAtFixed #-}


record ParamState : Set where
  no-eta-equality; pattern
  constructor MkParam
  field
    pWeight pActorTrace pCriticTrace : Int
open ParamState public

withParam :
  ∀ {a : Set} -> ParamState -> (Int -> Int -> Int -> a) -> a
withParam (MkParam w actorTrace criticTrace) k =
  k w actorTrace criticTrace

{-# COMPILE AGDA2HS ParamState #-}
{-# COMPILE AGDA2HS withParam #-}

dupParamStates : List ParamState -> (List ParamState × List ParamState)
dupParamStates parameters = parameters , parameters

@0 dupParamStatesSpec :
  ∀ parameters -> dupParamStates parameters ≡ (parameters , parameters)
dupParamStatesSpec parameters = refl

{-# COMPILE AGDA2HS dupParamStates #-}

record NetworkShape : Set where
  no-eta-equality; pattern
  constructor MkNetworkShape
  field
    observationDim hiddenDim recurrentLayers actionCount : Nat
open NetworkShape public

withNetworkShape :
  ∀ {a : Set} -> NetworkShape ->
  (Nat -> Nat -> Nat -> Nat -> a) -> a
withNetworkShape (MkNetworkShape observation hiddenWidth layers actions) k =
  k observation hiddenWidth layers actions

{-# COMPILE AGDA2HS NetworkShape #-}
{-# COMPILE AGDA2HS withNetworkShape #-}

defaultHiddenDim : Nat
defaultHiddenDim = 64

defaultNetworkShape : Nat -> Nat -> Nat -> NetworkShape
defaultNetworkShape observation layers actions =
  MkNetworkShape observation defaultHiddenDim layers actions

{-# COMPILE AGDA2HS defaultHiddenDim #-}
{-# COMPILE AGDA2HS defaultNetworkShape #-}

networkObservationDim : NetworkShape -> Nat
networkObservationDim = observationDim

networkHiddenDim : NetworkShape -> Nat
networkHiddenDim = hiddenDim

networkRecurrentLayers : NetworkShape -> Nat
networkRecurrentLayers = recurrentLayers

networkActionCount : NetworkShape -> Nat
networkActionCount = actionCount

networkShapeValid : NetworkShape -> Bool
networkShapeValid shape =
  withNetworkShape shape (λ observation hiddenWidth layers actions ->
    natLeBool 1 observation && natLeBool 1 hiddenWidth &&
    natLeBool 1 layers && natLeBool 1 actions)

listLengthNat : List a -> Nat
listLengthNat [] = 0
listLengthNat (_ ∷ xs) = 1 + listLengthNat xs
{-# COMPILE AGDA2HS listLengthNat #-}

fixedL2AlignedLength : List Int -> List Int -> Nat
fixedL2AlignedLength [] _ = 0
fixedL2AlignedLength (_ ∷ _) [] = 0
fixedL2AlignedLength (_ ∷ weights) (_ ∷ steps) =
  suc (fixedL2AlignedLength weights steps)

fixedL2WeightsWithStep :
  Integer -> Integer -> List Int -> List Int -> List Int
fixedL2WeightsWithStep _ _ [] _ = []
fixedL2WeightsWithStep _ _ (_ ∷ _) [] = []
fixedL2WeightsWithStep retention stepNumerator
  (weight ∷ weights) (step ∷ steps) =
  fixedL2WeightUpdateWithStep retention stepNumerator step weight ∷
  fixedL2WeightsWithStep retention stepNumerator weights steps

fixedL2Weights :
  Integer -> Int -> List Int -> List Int -> List Int
fixedL2Weights retention learningRate weights steps =
  fixedL2WeightsWithStep retention (fixedL2StepNumerator learningRate)
    weights steps

@0 fixedL2SucCong : ∀ {left right : Nat} ->
  left ≡ right -> suc left ≡ suc right
fixedL2SucCong refl = refl

@0 fixedL2WeightsBishop :
  (retention stepNumerator : Integer) ->
  (weights steps : List Int) ->
  listLengthNat (fixedL2WeightsWithStep retention stepNumerator weights steps) ≡
  fixedL2AlignedLength weights steps
fixedL2WeightsBishop _ _ [] _ = refl
fixedL2WeightsBishop _ _ (_ ∷ _) [] = refl
fixedL2WeightsBishop retention stepNumerator (_ ∷ weights) (_ ∷ steps) =
  fixedL2SucCong
    (fixedL2WeightsBishop retention stepNumerator weights steps)

{-# COMPILE AGDA2HS fixedL2AlignedLength #-}
{-# COMPILE AGDA2HS fixedL2WeightsWithStep #-}
{-# COMPILE AGDA2HS fixedL2Weights #-}

networkReplicateIntFrom :
  ∀ {@0 count : Nat} → NatRangeStream count → Int → List Int
networkReplicateIntFrom NatRangeDone _ = []
networkReplicateIntFrom (NatRangeYield remaining) value =
  split2 dupInt value (λ valueForHead valueForTail →
    valueForHead ∷
    networkReplicateIntFrom (remaining .force) valueForTail)

networkReplicate : Nat → Int → List Int
networkReplicate count value =
  networkReplicateIntFrom (rangeStreamFromList (rangeList count)) value

networkReplicateNatFrom :
  ∀ {@0 count : Nat} → NatRangeStream count → Nat → List Nat
networkReplicateNatFrom NatRangeDone _ = []
networkReplicateNatFrom (NatRangeYield remaining) value =
  split2 dupNat value (λ valueForHead valueForTail →
    valueForHead ∷
    networkReplicateNatFrom (remaining .force) valueForTail)

networkReplicateNat : Nat → Nat → List Nat
networkReplicateNat count value =
  networkReplicateNatFrom (rangeStreamFromList (rangeList count)) value

networkReplicateIntListFrom :
  ∀ {@0 count : Nat} →
  NatRangeStream count → List Int → List (List Int)
networkReplicateIntListFrom NatRangeDone _ = []
networkReplicateIntListFrom (NatRangeYield remaining) values =
  values ∷ networkReplicateIntListFrom (remaining .force) values

networkReplicateIntList : Nat → List Int → List (List Int)
networkReplicateIntList count values =
  networkReplicateIntListFrom (rangeStreamFromList (rangeList count)) values

listZerosFixed : Nat -> List Int
listZerosFixed count = networkReplicate count fixedZero

{-# COMPILE AGDA2HS listZerosFixed #-}

networkSumNat : List Nat -> Nat
networkSumNat [] = zero
networkSumNat (value ∷ values) =
  value + networkSumNat values

networkMaxNat : Nat -> Nat -> Nat
networkMaxNat left right = if left < right then right else left

networkPufferMinimalShape : NetworkShape -> Bool
networkPufferMinimalShape shape = networkObservationDim shape == 66

networkEncoderSlots : NetworkShape -> Nat
networkEncoderSlots shape =
  if networkPufferMinimalShape shape
  then 96 + 16 * networkHiddenDim shape
  else networkObservationDim shape * networkHiddenDim shape

networkDecoderSlots : NetworkShape -> Nat
networkDecoderSlots shape =
  networkHiddenDim shape * (2 * networkActionCount shape)

networkGruLayerSlots : NetworkShape -> Nat
networkGruLayerSlots shape =
  3 * networkHiddenDim shape * networkHiddenDim shape

networkCriticNoisePrefix : NetworkShape -> Nat
networkCriticNoisePrefix shape =
  networkEncoderSlots shape +
  networkHiddenDim shape * networkActionCount shape

networkCriticNoiseSuffix : NetworkShape -> Nat
networkCriticNoiseSuffix shape =
  networkRecurrentLayers shape * networkGruLayerSlots shape

networkMatrixSlots : NetworkShape -> List Nat
networkMatrixSlots shape =
  if networkPufferMinimalShape shape
  then
    96 ∷ (16 * networkHiddenDim shape) ∷
    networkDecoderSlots shape ∷
    networkReplicateNat (networkRecurrentLayers shape)
      (networkGruLayerSlots shape)
  else
    networkEncoderSlots shape ∷
    networkDecoderSlots shape ∷
    networkReplicateNat (networkRecurrentLayers shape)
      (networkGruLayerSlots shape)

{-
  SparseInit keeps one retained connection in each logical block:
  encoder matrices, actor output rows, critic action-value rows, and each candidate,
  update-gate and highway block. Splitting the decoder mask ensures a sparse
  actor mask cannot accidentally remove all critic-only noise parameters.
-}
networkMaskSlots : NetworkShape -> List Nat
networkMaskSlots shape =
  if networkPufferMinimalShape shape
  then
    96 ∷ (16 * networkHiddenDim shape) ∷
    (networkHiddenDim shape * networkActionCount shape) ∷
    (networkHiddenDim shape * networkActionCount shape) ∷
    networkReplicateNat (3 * networkRecurrentLayers shape)
      (networkHiddenDim shape * networkHiddenDim shape)
  else
    networkEncoderSlots shape ∷
    (networkHiddenDim shape * networkActionCount shape) ∷
    (networkHiddenDim shape * networkActionCount shape) ∷
    networkReplicateNat (3 * networkRecurrentLayers shape)
      (networkHiddenDim shape * networkHiddenDim shape)

networkMatrixFanIns : NetworkShape -> List Nat
networkMatrixFanIns shape =
  if networkPufferMinimalShape shape
  then
    6 ∷ 16 ∷ networkHiddenDim shape ∷
    networkReplicateNat (networkRecurrentLayers shape)
      (networkHiddenDim shape)
  else
    networkObservationDim shape ∷
    networkHiddenDim shape ∷
    networkReplicateNat (networkRecurrentLayers shape)
      (networkHiddenDim shape)

networkWeightCount : NetworkShape -> Nat
networkWeightCount shape = networkSumNat (networkMatrixSlots shape)

networkDecoderOffset : NetworkShape -> Nat
networkDecoderOffset = networkEncoderSlots

networkRecurrentOffset : NetworkShape -> Nat -> Nat
networkRecurrentOffset shape layer =
  networkEncoderSlots shape + networkDecoderSlots shape +
  layer * networkGruLayerSlots shape

{-# COMPILE AGDA2HS networkObservationDim #-}
{-# COMPILE AGDA2HS networkPufferMinimalShape #-}
{-# COMPILE AGDA2HS networkHiddenDim #-}
{-# COMPILE AGDA2HS networkRecurrentLayers #-}
{-# COMPILE AGDA2HS networkActionCount #-}
{-# COMPILE AGDA2HS networkShapeValid #-}
{-# COMPILE AGDA2HS networkReplicateIntFrom #-}
{-# COMPILE AGDA2HS networkReplicate #-}
{-# COMPILE AGDA2HS networkReplicateNatFrom #-}
{-# COMPILE AGDA2HS networkReplicateNat #-}
{-# COMPILE AGDA2HS networkReplicateIntListFrom #-}
{-# COMPILE AGDA2HS networkReplicateIntList #-}
{-# COMPILE AGDA2HS networkSumNat #-}
{-# COMPILE AGDA2HS networkMaxNat #-}
{-# COMPILE AGDA2HS networkEncoderSlots #-}
{-# COMPILE AGDA2HS networkDecoderSlots #-}
{-# COMPILE AGDA2HS networkGruLayerSlots #-}
{-# COMPILE AGDA2HS networkCriticNoisePrefix #-}
{-# COMPILE AGDA2HS networkCriticNoiseSuffix #-}
{-# COMPILE AGDA2HS networkMatrixSlots #-}
{-# COMPILE AGDA2HS networkMaskSlots #-}
{-# COMPILE AGDA2HS networkMatrixFanIns #-}
{-# COMPILE AGDA2HS networkWeightCount #-}
{-# COMPILE AGDA2HS networkDecoderOffset #-}
{-# COMPILE AGDA2HS networkRecurrentOffset #-}

data MinGruFrame : Set where
  MkMinGruFrame : List Int -> List Int -> MinGruFrame

{-# COMPILE AGDA2HS MinGruFrame #-}

withMinGruFrame :
  ∀ {a : Set} -> MinGruFrame ->
  (List Int -> List Int -> a) -> a
withMinGruFrame (MkMinGruFrame observation noise) k =
  k observation noise

{-# COMPILE AGDA2HS withMinGruFrame #-}


data Model : Set where
  MkModel :
    NetworkShape -> List ParamState -> List MinGruFrame ->
    Bool -> Nat -> Model

{-# COMPILE AGDA2HS Model #-}

withModel :
  ∀ {a : Set} -> Model ->
  (NetworkShape -> List ParamState -> List MinGruFrame ->
   Bool -> Nat -> a) -> a
withModel (MkModel shape params frames hasPending action) k =
  k shape params frames hasPending action

{-# COMPILE AGDA2HS withModel #-}

modelAction : Model -> Nat
modelAction (MkModel _ _ _ _ action) = action

{-# COMPILE AGDA2HS modelAction #-}

data ModelStepResult : Set where
  ModelStepReady : Model -> ModelStepResult
  ModelStepObservationSizeMismatch : Nat -> Nat -> ModelStepResult

{-# COMPILE AGDA2HS ModelStepResult #-}

sigmoidAff : Int -> Int
sigmoidAff x =
  let z = fixedExp (fixedSub fixedZero (absAff x))
      denominator = fixedAdd fixedOne z
  in if x < fixedZero then fixedDiv z denominator
     else fixedDiv fixedOne denominator

sigmoidSlopeAff : Int -> Int
sigmoidSlopeAff x =
  let probability = sigmoidAff x
  in fixedMul probability (fixedSub fixedOne probability)

pufferCandidateAff : Int -> Int
pufferCandidateAff x =
  if x < fixedZero then sigmoidAff x else fixedAdd x (fixedRatio 1 2)


{-
  Kelly's canonical full-Kelly log-wealth utility. The admissible domain is
  1 + fR > 0. No clipping or finite bankruptcy sentinel is applied.
-}
kellyGrossWealth : Int -> Int -> Int
kellyGrossWealth fraction simpleReturn = fixedAdd fixedOne (fixedMul fraction simpleReturn)

kellyReturnAdmissible : Int -> Int -> Bool
kellyReturnAdmissible fraction simpleReturn =
  kellyGrossWealth fraction simpleReturn > fixedZero

kellyLogGrowth : Int -> Int -> Int
kellyLogGrowth fraction simpleReturn =
  fixedLog1pInteger (fixedMul fraction simpleReturn)

{-# COMPILE AGDA2HS sigmoidAff #-}
{-# COMPILE AGDA2HS sigmoidSlopeAff #-}
{-# COMPILE AGDA2HS pufferCandidateAff #-}
{-# COMPILE AGDA2HS kellyGrossWealth #-}
{-# COMPILE AGDA2HS kellyReturnAdmissible #-}
{-# COMPILE AGDA2HS kellyLogGrowth #-}

{-
  Marsaglia's polar method. Each Philox4x32 block supplies two
  candidate pairs. A 32-block bound preserves the previous 64-candidate cap.
-}
normalPolarTry : Int -> Int -> Bool × (Int × Int)
normalPolarTry u v =
  let radius = fixedAdd (fixedMul u u) (fixedMul v v)
  in if radius <= fixedZero then
       (False , (fixedZero , fixedZero))
     else if fixedOne <= radius then
       (False , (fixedZero , fixedZero))
     else
       let radialScale =
             fixedMul (fixedRatio 2 1)
               (fixedSub fixedZero (fixedLog radius))
           factor = fixedSqrtRatio radialScale radius
       in (True , (fixedMul u factor , fixedMul v factor))

normalPolarAttemptFromRange :
  Int → Int → Nat → Nat → Nat → Nat → Nat →
  ∀ {@0 count : Nat} → NatRangeStream count → Int × Int
normalPolarAttemptFromRange
  key0 key1 episode stepIndex site baseBlock block NatRangeDone =
  fixedZero , fixedZero
normalPolarAttemptFromRange
  key0 key1 episode stepIndex site baseBlock block
  (NatRangeYield remaining) =
  let words = philox4x32Core
        (intToWord32 key0) (intToWord32 key1)
        (word32 (toInteger episode)) (word32 (toInteger stepIndex))
        (word32 (toInteger site)) (word32 (toInteger (baseBlock + block)))
      (firstAccepted , firstValue) =
        normalPolarTry
          (philoxWord32CenteredFixed (philoxFirstWord words))
          (philoxWord32CenteredFixed (philoxSecondWord words))
      (secondAccepted , secondValue) =
        normalPolarTry
          (philoxWord32CenteredFixed (philoxThirdWord words))
          (philoxWord32CenteredFixed (philoxFourthWord words))
  in if firstAccepted then firstValue
     else if secondAccepted then secondValue
     else normalPolarAttemptFromRange key0 key1 episode stepIndex site
            baseBlock (suc block) (remaining .force)

normalPolarAttemptFrom :
  Int → Int → Nat → Nat → Nat → Nat → Nat → Nat → Int × Int
normalPolarAttemptFrom key0 key1 episode stepIndex site baseBlock block count =
  normalPolarAttemptFromRange key0 key1 episode stepIndex site baseBlock block
    (rangeStreamFromList (rangeList count))

normalPolarAttempt :
  Nat → Int → Int → Nat → Nat → Nat → Nat → Nat → Int × Int
normalPolarAttempt fuel key0 key1 episode stepIndex site baseBlock block =
  normalPolarAttemptFrom key0 key1 episode stepIndex site baseBlock block fuel

{-# COMPILE AGDA2HS normalPolarTry #-}
{-# COMPILE AGDA2HS normalPolarAttemptFromRange #-}
{-# COMPILE AGDA2HS normalPolarAttemptFrom #-}
{-# COMPILE AGDA2HS normalPolarAttempt #-}

normalMarsagliaPolarPair :
  Int -> Int -> Nat -> Nat -> Nat -> Nat -> Int × Int
normalMarsagliaPolarPair key0 key1 episode stepIndex site pairIndex =
  normalPolarAttempt 32 key0 key1 episode stepIndex site
    (pairIndex * 32) 0

{-# COMPILE AGDA2HS normalMarsagliaPolarPair #-}

normalMarsagliaPolar :
  Int -> Int -> Nat -> Nat -> Nat -> Nat -> Int
normalMarsagliaPolar key0 key1 episode stepIndex site sampleIndex =
  let pairIndex = word32Half sampleIndex
      useSecond = word32Odd sampleIndex
  in withPair
       (normalMarsagliaPolarPair key0 key1 episode stepIndex site pairIndex)
       (λ first second -> if useSecond then second else first)

signedSqrtNormal : Int -> Int
signedSqrtNormal x =
  if x < fixedZero
  then fixedSub fixedZero (fixedSqrt (absAff x))
  else fixedSqrt (absAff x)

{-# COMPILE AGDA2HS signedSqrtNormal #-}

factorizedNoisePairValue : Bool -> (Int × Int) -> Int
factorizedNoisePairValue useSecond (first , second) =
  signedSqrtNormal (if useSecond then second else first)

{-# COMPILE AGDA2HS factorizedNoisePairValue #-}

factorizedNoisePairBoth : (Int × Int) -> List Int
factorizedNoisePairBoth (first , second) =
  signedSqrtNormal first ∷ signedSqrtNormal second ∷ []

factorizedNoiseFactorsFromRangeEven :
  Int → Int → Nat → Nat → Nat → Nat →
  ∀ {@0 count : Nat} → NatRangeStream count → List Int
factorizedNoiseFactorsFromRangeEven
  key0 key1 episode stepIndex site index NatRangeDone =
  factorizedNoisePairValue False
    (normalMarsagliaPolarPair key0 key1 episode stepIndex site
      (word32Half index)) ∷ []
factorizedNoiseFactorsFromRangeEven
  key0 key1 episode stepIndex site index (NatRangeYield remaining) =
  appendList
    (factorizedNoisePairBoth
      (normalMarsagliaPolarPair key0 key1 episode stepIndex site
        (word32Half index)))
    (factorizedNoiseFactorsFromRangeEven key0 key1 episode stepIndex site
      (suc (suc index)) (remaining .force))

factorizedNoiseFactorsFromRange :
  Int → Int → Nat → Nat → Nat → Nat →
  ∀ {@0 count : Nat} → NatRangeStream count → List Int
factorizedNoiseFactorsFromRange
  key0 key1 episode stepIndex site index NatRangeDone = []
factorizedNoiseFactorsFromRange
  key0 key1 episode stepIndex site index (NatRangeYield remaining) =
  if word32Odd index
  then
    factorizedNoisePairValue True
      (normalMarsagliaPolarPair key0 key1 episode stepIndex site
        (word32Half index)) ∷
    factorizedNoiseFactorsFromRange key0 key1 episode stepIndex site
      (suc index) (remaining .force)
  else
    factorizedNoiseFactorsFromRangeEven key0 key1 episode stepIndex site
      index (remaining .force)

factorizedNoiseFactorsFrom :
  Int → Int → Nat → Nat → Nat → Nat → Nat → List Int
factorizedNoiseFactorsFrom key0 key1 episode stepIndex site index count =
  factorizedNoiseFactorsFromRange key0 key1 episode stepIndex site index
    (rangeStreamFromList (rangeList count))


factorizedNoiseFactors :
  Int → Int → Nat → Nat → Nat → Nat → Nat → List Int
factorizedNoiseFactors key0 key1 episode stepIndex site index count =
  factorizedNoiseFactorsFrom key0 key1 episode stepIndex site index count

factorizedNoiseRow : Int -> List Int -> List Int
factorizedNoiseRow _ [] = []
factorizedNoiseRow outputFactor (inputFactor ∷ inputs) =
  fixedSub fixedZero (fixedMul inputFactor outputFactor) ∷
  factorizedNoiseRow outputFactor inputs

factorizedNoiseRows : List Int -> List Int -> List Int
factorizedNoiseRows [] _ = []
factorizedNoiseRows (outputFactor ∷ outputs) inputs =
  appendList (factorizedNoiseRow outputFactor inputs)
    (factorizedNoiseRows outputs inputs)

factorizedMatrixNoise :
  Int -> Int -> Nat -> Nat -> Nat -> Nat -> Nat -> List Int
factorizedMatrixNoise key0 key1 episode stepIndex site inputDim outputDim =
  let inputFactors =
        factorizedNoiseFactors key0 key1 episode stepIndex site zero inputDim
      outputFactors =
        factorizedNoiseFactors key0 key1 episode stepIndex site
          inputDim outputDim
  in factorizedNoiseRows outputFactors inputFactors

{-
  Critic-only NoisyNet vector. The encoder, shared recurrent trunk and actor
  rows receive zero perturbation. The A critic action-value rows receive
  factorized H-by-A noise. Prefix/suffix lengths align this
  vector with the flattened encoder, decoder and recurrent parameter blocks.
-}
modelNoiseVector :
  Int -> Int -> Nat -> Nat -> Nat -> NetworkShape -> List Int
modelNoiseVector key0 key1 episode stepIndex site shape =
  appendList
    (networkReplicate (networkCriticNoisePrefix shape) fixedZero)
    (appendList
      (factorizedMatrixNoise key0 key1 episode stepIndex (site + 2)
        (networkHiddenDim shape) (networkActionCount shape))
      (networkReplicate (networkCriticNoiseSuffix shape) fixedZero))

{-# COMPILE AGDA2HS modelNoiseVector #-}

{-# COMPILE AGDA2HS factorizedNoisePairBoth #-}
{-# COMPILE AGDA2HS factorizedNoiseFactorsFromRange #-}
{-# COMPILE AGDA2HS factorizedNoiseFactorsFromRangeEven #-}
{-# COMPILE AGDA2HS factorizedNoiseFactorsFrom #-}
{-# COMPILE AGDA2HS factorizedNoiseFactors #-}
{-# COMPILE AGDA2HS factorizedNoiseRow #-}
{-# COMPILE AGDA2HS factorizedNoiseRows #-}
{-# COMPILE AGDA2HS factorizedMatrixNoise #-}



{-
  Decoupled-weight-decay SGD ascent:
    w_(t+1) = (1 - lr * lambda) * w_t + lr * delta * (e_actor + e_critic).
  No momentum state, sign projection, true-online correction, or adaptive
  preconditioner is used.
-}
sgdDecoupledWeightDecayStream :
  Int -> Int -> List ParamState -> List Int -> List ParamState
sgdDecoupledWeightDecayStream _ _ [] _ = []
sgdDecoupledWeightDecayStream _ _ (_ ∷ _) [] = []
sgdDecoupledWeightDecayStream learningRate l2Decay
  (p ∷ ps) (gradient ∷ gradients) =
  withParam p (λ weight actorTrace criticTrace →
    let weightNext =
          fixedL2WeightAscentWithStep
            (fixedL2RetentionNumerator learningRate l2Decay)
            (fixedL2StepNumerator learningRate)
            gradient weight
    in MkParam weightNext actorTrace criticTrace ∷
       sgdDecoupledWeightDecayStream learningRate l2Decay ps gradients)

{-# COMPILE AGDA2HS sgdDecoupledWeightDecayStream #-}

{-
  Puffer-style reverse scan. The forward pass stores each layer's input,
  previous carry and three affine projections. The backward pass traverses
  frames and layers in reverse, accumulating parameter and noise-scale
  cotangents directly. No expression syntax or dynamically built worklist.
-}

data PufferEntityCache : Set where
  MkPufferEntityCache : List Int -> List Int -> List Int -> PufferEntityCache

{-# COMPILE AGDA2HS PufferEntityCache #-}

data EncoderCache : Set where
  GenericEncoderCache : List Int -> EncoderCache
  PufferEncoderCache : List PufferEntityCache -> List Nat -> EncoderCache

{-# COMPILE AGDA2HS EncoderCache #-}

data MinGruLayerCache : Set where
  MkMinGruLayerCache :
    Nat -> List Int -> List Int -> List Int -> MinGruLayerCache

{-# COMPILE AGDA2HS MinGruLayerCache #-}

data MinGruFrameCache : Set where
  MkMinGruFrameCache :
    MinGruFrame -> EncoderCache -> List MinGruLayerCache ->
    MinGruFrameCache

{-# COMPILE AGDA2HS MinGruFrameCache #-}

paramWeights : List ParamState -> List Int
paramWeights [] = []
paramWeights (mu ∷ sigma ∷ rest) =
  withParam mu (λ wMu _ _ ->
    withParam sigma (λ wSigma _ _ ->
      wMu ∷ wSigma ∷ paramWeights rest))
paramWeights _ = []

{-# COMPILE AGDA2HS paramWeights #-}

modelSelectedWeights : Model -> List Int
modelSelectedWeights (MkModel _ params _ _ _) = paramWeights params

{-# COMPILE AGDA2HS modelSelectedWeights #-}

linearWeight : List ParamState -> List Int -> Nat -> Int
linearWeight params noise index =
  let values = paramWeights params
      mean = listAtFixed (2 * index) fixedZero values
      sigma = listAtFixed (suc (2 * index)) fixedZero values
      epsilon = listAtFixed index fixedZero noise
  in fixedAdd mean (fixedMul sigma epsilon)

{-# COMPILE AGDA2HS linearWeight #-}

linearRowFrom :
  List ParamState -> List Int -> Nat -> Nat -> Nat -> Nat ->
  List Int -> Int -> Int
linearRowFrom _ _ _ _ _ _ [] total = total
linearRowFrom params noise offset inputWidth outputRow inputIndex
  (value ∷ values) total =
  let weightIndex = offset + outputRow * inputWidth + inputIndex
      weight = linearWeight params noise weightIndex
  in linearRowFrom params noise offset inputWidth outputRow
       (suc inputIndex) values
       (fixedAdd total (fixedMul weight value))

linearRow :
  List ParamState -> List Int -> Nat -> Nat -> Nat ->
  List Int -> Int
linearRow params noise offset inputWidth outputRow input =
  linearRowFrom params noise offset inputWidth outputRow zero input fixedZero

linearVectorFromRange :
  List ParamState → List Int → Nat → Nat → Nat →
  ∀ {@0 count : Nat} → NatRangeStream count → List Int → List Int
linearVectorFromRange params noise offset inputWidth outputRow
  NatRangeDone input = []
linearVectorFromRange params noise offset inputWidth outputRow
  (NatRangeYield remaining) input =
  linearRow params noise offset inputWidth outputRow input ∷
  linearVectorFromRange params noise offset inputWidth (suc outputRow)
    (remaining .force) input

linearVectorFrom :
  List ParamState → List Int → Nat → Nat → Nat → Nat →
  List Int → List Int
linearVectorFrom params noise offset inputWidth outputRow count input =
  linearVectorFromRange params noise offset inputWidth outputRow
    (rangeStreamFromList (rangeList count)) input

{-# COMPILE AGDA2HS linearRowFrom #-}
{-# COMPILE AGDA2HS linearRow #-}
{-# COMPILE AGDA2HS linearVectorFromRange #-}
{-# COMPILE AGDA2HS linearVectorFrom #-}
linearVector :
  List ParamState -> List Int -> Nat -> Nat -> Nat ->
  List Int -> List Int
linearVector params noise offset inputWidth outputWidth input =
  linearVectorFrom params noise offset inputWidth zero outputWidth input

{-# COMPILE AGDA2HS linearVector #-}

reluAff : Int -> Int
reluAff value = if fixedZero < value then value else fixedZero

reluSlopeAff : Int -> Int
reluSlopeAff value = if fixedZero < value then fixedOne else fixedZero

pufferCandidateSlope : Int -> Int
pufferCandidateSlope value =
  if value < fixedZero then sigmoidSlopeAff value else fixedOne

{-# COMPILE AGDA2HS reluAff #-}
{-# COMPILE AGDA2HS reluSlopeAff #-}
{-# COMPILE AGDA2HS pufferCandidateSlope #-}

reluVector : List Int -> List Int
reluVector [] = []
reluVector (value ∷ values) = reluAff value ∷ reluVector values

reluBackward : List Int -> List Int -> List Int
reluBackward [] _ = []
reluBackward _ [] = []
reluBackward (value ∷ values) (gradient ∷ gradients) =
  fixedMul gradient (reluSlopeAff value) ∷
  reluBackward values gradients

{-# COMPILE AGDA2HS reluVector #-}
{-# COMPILE AGDA2HS reluBackward #-}

addIntVectors : List Int -> List Int -> List Int
addIntVectors [] _ = []
addIntVectors _ [] = []
addIntVectors (left ∷ lefts) (right ∷ rights) =
  fixedAdd left right ∷ addIntVectors lefts rights

addAtFixedFromRange :
  ∀ {@0 count : Nat} →
  NatRangeStream count → Int → List Int → List Int
addAtFixedFromRange _ _ [] = []
addAtFixedFromRange NatRangeDone amount (value ∷ values) =
  fixedAdd value amount ∷ values
addAtFixedFromRange (NatRangeYield remaining) amount (value ∷ values) =
  value ∷ addAtFixedFromRange (remaining .force) amount values

addAtFixedFrom : Nat → Int → List Int → List Int
addAtFixedFrom index amount values =
  addAtFixedFromRange (rangeStreamFromList (rangeList index)) amount values

addAtFixed : Nat → Int → List Int → List Int
addAtFixed = addAtFixedFrom

linearBackwardInputs :
  List ParamState -> List Int -> Nat -> Nat -> Nat -> Nat ->
  List Int -> Int -> List Int -> List Int ->
  List Int × List Int
linearBackwardInputs _ _ _ _ _ _ [] _ inputGradient parameterGradient =
  inputGradient , parameterGradient
linearBackwardInputs params noise offset inputWidth outputRow inputIndex
  (value ∷ values) outputGradient inputGradient parameterGradient =
  let weightIndex = offset + outputRow * inputWidth + inputIndex
      weight = linearWeight params noise weightIndex
      weightGradient = fixedMul outputGradient value
      meanIndex = 2 * weightIndex
      sigmaIndex = suc meanIndex
      inputContribution = fixedMul outputGradient weight
      sigmaContribution =
        fixedMul weightGradient (listAtFixed weightIndex fixedZero noise)
      nextInputGradient =
        addAtFixed inputIndex inputContribution inputGradient
      nextParameterGradient =
        addAtFixed sigmaIndex sigmaContribution
          (addAtFixed meanIndex weightGradient parameterGradient)
  in linearBackwardInputs params noise offset inputWidth outputRow
       (suc inputIndex) values outputGradient
       nextInputGradient nextParameterGradient

linearBackwardRows :
  List ParamState -> List Int -> Nat -> Nat -> Nat -> List Int ->
  List Int -> List Int -> List Int ->
  List Int × List Int
linearBackwardRows _ _ _ _ _ _ [] inputGradient parameterGradient =
  inputGradient , parameterGradient
linearBackwardRows params noise offset inputWidth outputRow input
  (outputGradient ∷ outputGradients) inputGradient parameterGradient =
  case linearBackwardInputs params noise offset inputWidth outputRow zero
      input outputGradient inputGradient parameterGradient of λ where
    (nextInputGradient , nextParameterGradient) →
      linearBackwardRows params noise offset inputWidth (suc outputRow)
        input outputGradients nextInputGradient nextParameterGradient

linearBackward :
  List ParamState -> List Int -> Nat -> Nat -> Nat ->
  List Int -> List Int -> List Int -> List Int ->
  List Int × List Int
linearBackward params noise offset inputWidth firstRow input
  outputGradients inputGradient parameterGradient =
  linearBackwardRows params noise offset inputWidth firstRow input
    outputGradients inputGradient parameterGradient

{-# COMPILE AGDA2HS addAtFixedFromRange #-}
{-# COMPILE AGDA2HS addAtFixedFrom #-}
{-# COMPILE AGDA2HS addIntVectors #-}
{-# COMPILE AGDA2HS addAtFixed #-}
{-# COMPILE AGDA2HS linearBackwardInputs #-}
{-# COMPILE AGDA2HS linearBackwardRows #-}
{-# COMPILE AGDA2HS linearBackward #-}

splitAtNatAffineRange :
  ∀ {@0 count : Nat} →
  NatRangeStream count → List Int → List Int × List Int
splitAtNatAffineRange NatRangeDone values = [] , values
splitAtNatAffineRange (NatRangeYield remaining) [] = [] , []
splitAtNatAffineRange (NatRangeYield remaining) (value ∷ values) =
  case splitAtNatAffineRange (remaining .force) values of λ where
    (front , back) → (value ∷ front , back)

splitAtNatAffineFrom : Nat → List Int → List Int × List Int
splitAtNatAffineFrom width values =
  splitAtNatAffineRange (rangeStreamFromList (rangeList width)) values

splitAtNatAffine : Nat → List Int → List Int × List Int
splitAtNatAffine = splitAtNatAffineFrom

{-# COMPILE AGDA2HS splitAtNatAffineRange #-}
{-# COMPILE AGDA2HS splitAtNatAffineFrom #-}
{-# COMPILE AGDA2HS splitAtNatAffine #-}

splitTriple : Nat -> List Int -> List Int × (List Int × List Int)
splitTriple width values =
  case splitAtNatAffine width values of λ where
    (candidates , rest) →
      case splitAtNatAffine width rest of λ where
        (gates , highways) →
          (candidates , (gates , highways))

{-# COMPILE AGDA2HS splitTriple #-}

pufferEntityInputsFrom :
  Int -> Int -> List Int -> List (List Int)
pufferEntityInputsFrom self0 self1
  (point0 ∷ point1 ∷ point2 ∷ point3 ∷ points) =
  split2 dupInt self0 (λ entitySelf0 restSelf0 ->
    split2 dupInt self1 (λ entitySelf1 restSelf1 ->
      (entitySelf0 ∷ entitySelf1 ∷ point0 ∷ point1 ∷
        point2 ∷ point3 ∷ []) ∷
      pufferEntityInputsFrom restSelf0 restSelf1 points))
pufferEntityInputsFrom _ _ _ = []

pufferEntityInputs : List Int -> List (List Int)
pufferEntityInputs (self0 ∷ self1 ∷ points) =
  pufferEntityInputsFrom self0 self1 points
pufferEntityInputs _ = []

pufferEntityCache :
  List ParamState -> List Int -> Nat -> List Int -> PufferEntityCache
pufferEntityCache params noise hiddenWidth input =
  let hiddenValues = reluVector (linearVector params noise zero 6 16 input)
      output = linearVector params noise 96 16 hiddenWidth hiddenValues
  in MkPufferEntityCache input hiddenValues output

pufferEntityCaches :
  List ParamState -> List Int -> Nat -> List (List Int) ->
  List PufferEntityCache
pufferEntityCaches _ _ _ [] = []
pufferEntityCaches params noise hiddenWidth (input ∷ inputs) =
  pufferEntityCache params noise hiddenWidth input ∷
  pufferEntityCaches params noise hiddenWidth inputs

pufferPoolSelect : Int -> Nat -> Int -> Nat -> Int × Nat
pufferPoolSelect best bestIndex candidate candidateIndex =
  if best < candidate then candidate , candidateIndex
  else best , bestIndex

poolFeatureFrom :
  Nat -> List PufferEntityCache -> Nat -> Int -> Nat -> Int × Nat
poolFeatureFrom _ [] _ best bestIndex = best , bestIndex
poolFeatureFrom feature
  (MkPufferEntityCache _ _ output ∷ entities)
  index best bestIndex =
  case pufferPoolSelect best bestIndex
      (listAtFixed feature fixedZero output) index of λ where
    (nextBest , nextBestIndex) →
      poolFeatureFrom feature entities (suc index) nextBest nextBestIndex

poolFeature : Nat -> List PufferEntityCache -> Int × Nat
poolFeature _ [] = fixedZero , zero
poolFeature feature
  (MkPufferEntityCache _ _ firstOutput ∷ entities) =
  poolFeatureFrom feature entities (suc zero)
    (listAtFixed feature fixedZero firstOutput) zero

poolFeaturesFromRange :
  Nat → ∀ {@0 count : Nat} →
  NatRangeStream count → List PufferEntityCache → List Int × List Nat
poolFeaturesFromRange feature NatRangeDone entities = [] , []
poolFeaturesFromRange feature (NatRangeYield remaining) entities =
  case poolFeature feature entities of λ where
    (value , winner) →
      case poolFeaturesFromRange (suc feature) (remaining .force) entities of λ where
        (values , winners) →
          (value ∷ values , winner ∷ winners)

poolFeaturesFrom :
  Nat → Nat → List PufferEntityCache → List Int × List Nat
poolFeaturesFrom feature count entities =
  poolFeaturesFromRange feature (rangeStreamFromList (rangeList count)) entities

pufferMinimalEncoder :
  List ParamState -> List Int -> List Int -> Nat -> List Int
pufferMinimalEncoder params noise observation hiddenWidth =
  let entities = pufferEntityCaches params noise hiddenWidth
        (pufferEntityInputs observation)
  in fst (poolFeaturesFrom zero hiddenWidth entities)

pufferEncoderForward :
  List ParamState -> NetworkShape -> List Int -> List Int ->
  List Int × EncoderCache
pufferEncoderForward params shape noise observation =
  let entities = pufferEntityCaches params noise
        (networkHiddenDim shape) (pufferEntityInputs observation)
  in case poolFeaturesFrom zero (networkHiddenDim shape) entities of λ where
    (output , winners) → (output , PufferEncoderCache entities winners)

encoderForward :
  List ParamState -> NetworkShape -> List Int -> List Int ->
  List Int × EncoderCache
encoderForward params shape noise observation =
  if networkPufferMinimalShape shape
  then pufferEncoderForward params shape noise observation
  else
    (linearVector params noise zero
       (networkObservationDim shape) (networkHiddenDim shape) observation ,
     GenericEncoderCache observation)

poolEntityGradientFrom :
  Nat -> Nat -> List Nat -> List Int -> List Int
poolEntityGradientFrom _ _ [] _ = []
poolEntityGradientFrom entityIndex feature
  (winner ∷ winners) outputGradient =
  (if winner == entityIndex
   then listAtFixed feature fixedZero outputGradient
   else fixedZero) ∷
  poolEntityGradientFrom entityIndex (suc feature) winners outputGradient

poolEntityGradient :
  Nat -> List Nat -> List Int -> List Int
poolEntityGradient entityIndex winners outputGradient =
  poolEntityGradientFrom entityIndex zero winners outputGradient

pufferEntityBackward :
  List ParamState -> List Int -> Nat -> List Nat -> List Int ->
  PufferEntityCache -> List Int -> List Int
pufferEntityBackward params noise entityIndex winners outputGradient
  (MkPufferEntityCache input hiddenValues _) parameterGradient =
  case linearBackward params noise 96 16 zero hiddenValues
      (poolEntityGradient entityIndex winners outputGradient)
      (listZerosFixed (listLengthNat hiddenValues)) parameterGradient of λ where
    (hiddenGradient , secondGradient) →
      let reluGradient = reluBackward hiddenValues hiddenGradient
      in snd
        (linearBackward params noise zero 6 zero input reluGradient
          (listZerosFixed (listLengthNat input)) secondGradient)

pufferEntitiesBackward :
  List ParamState -> List Int -> Nat -> List Nat -> List Int ->
  List PufferEntityCache -> List Int -> List Int
pufferEntitiesBackward _ _ _ _ _ [] parameterGradient = parameterGradient
pufferEntitiesBackward params noise entityIndex winners outputGradient
  (entity ∷ entities) parameterGradient =
  pufferEntitiesBackward params noise (suc entityIndex) winners
    outputGradient entities
    (pufferEntityBackward params noise entityIndex winners outputGradient
      entity parameterGradient)

encoderBackward :
  List ParamState -> NetworkShape -> List Int -> EncoderCache ->
  List Int -> List Int -> List Int
encoderBackward params shape noise (GenericEncoderCache observation)
  outputGradient parameterGradient =
  snd
    (linearBackward params noise zero (networkObservationDim shape) zero
      observation outputGradient
      (listZerosFixed (listLengthNat observation)) parameterGradient)
encoderBackward params _ noise
  (PufferEncoderCache entities winners) outputGradient parameterGradient =
  pufferEntitiesBackward params noise zero winners outputGradient entities
    parameterGradient

basisCotangentFromRange :
  Nat → ∀ {@0 count : Nat} →
  NatRangeStream count → Nat → List Int
basisCotangentFromRange _ NatRangeDone _ = []
basisCotangentFromRange index (NatRangeYield remaining) selected =
  (if index == selected then fixedOne else fixedZero) ∷
  basisCotangentFromRange (suc index) (remaining .force) selected

basisCotangentFromIndices : Nat → Nat → Nat → List Int
basisCotangentFromIndices index width selected =
  basisCotangentFromRange index (rangeStreamFromList (rangeList width)) selected

basisCotangentFrom : Nat → Nat → Nat → List Int
basisCotangentFrom = basisCotangentFromIndices

{-# COMPILE AGDA2HS basisCotangentFromRange #-}
{-# COMPILE AGDA2HS basisCotangentFromIndices #-}
{-# COMPILE AGDA2HS basisCotangentFrom #-}

basisCotangent : Nat -> Nat -> List Int
basisCotangent width selected =
  basisCotangentFrom zero width selected

pufferEncoderCotangents :
  List ParamState -> List Int -> List Int -> Nat -> Nat -> List Int
pufferEncoderCotangents params noise observation hiddenWidth feature =
  let shape = MkNetworkShape 66 hiddenWidth zero zero
  in case encoderForward params shape noise observation of λ where
    (_ , cache) →
      encoderBackward params shape noise cache
        (basisCotangent hiddenWidth feature)
        (listZerosFixed (listLengthNat params))

{-# COMPILE AGDA2HS pufferEntityInputsFrom #-}
{-# COMPILE AGDA2HS pufferEntityInputs #-}
{-# COMPILE AGDA2HS pufferEntityCache #-}
{-# COMPILE AGDA2HS pufferEntityCaches #-}
{-# COMPILE AGDA2HS pufferPoolSelect #-}
{-# COMPILE AGDA2HS poolFeatureFrom #-}
{-# COMPILE AGDA2HS poolFeature #-}
{-# COMPILE AGDA2HS poolFeaturesFromRange #-}
{-# COMPILE AGDA2HS poolFeaturesFrom #-}
{-# COMPILE AGDA2HS pufferMinimalEncoder #-}
{-# COMPILE AGDA2HS pufferEncoderForward #-}
{-# COMPILE AGDA2HS encoderForward #-}
{-# COMPILE AGDA2HS poolEntityGradientFrom #-}
{-# COMPILE AGDA2HS poolEntityGradient #-}
{-# COMPILE AGDA2HS pufferEntityBackward #-}
{-# COMPILE AGDA2HS pufferEntitiesBackward #-}
{-# COMPILE AGDA2HS encoderBackward #-}
{-# COMPILE AGDA2HS basisCotangent #-}
{-# COMPILE AGDA2HS pufferEncoderCotangents #-}

minGruForwardUnits :
  List Int -> List Int -> List Int -> List Int -> List Int ->
  List Int × List Int
minGruForwardUnits
  (previous ∷ previousStates) (input ∷ inputs)
  (candidatePre ∷ candidatePres) (gatePre ∷ gatePres)
  (highwayPre ∷ highwayPres) =
  let candidate = pufferCandidateAff candidatePre
      gate = sigmoidAff gatePre
  in split2 dupInt (sigmoidAff highwayPre)
       (λ highwayForState highwayForInput →
         split2 dupInt
           (fixedAdd previous (fixedMul gate (fixedSub candidate previous)))
           (λ nextForOutput nextForState →
             let output =
                   fixedAdd (fixedMul highwayForState nextForOutput)
                     (fixedMul (fixedSub fixedOne highwayForInput) input)
             in withPair
                  (minGruForwardUnits previousStates inputs candidatePres
                    gatePres highwayPres)
                  (λ nextStates outputs →
                    (nextForState ∷ nextStates , output ∷ outputs))))
minGruForwardUnits _ _ _ _ _ = [] , []

{-# COMPILE AGDA2HS minGruForwardUnits #-}

minGruLayerForward :
  List ParamState -> NetworkShape -> List Int -> Nat ->
  List Int -> List Int ->
  List Int × (List Int × MinGruLayerCache)
minGruLayerForward params shape noise layer previous input =
  let hiddenWidth = networkHiddenDim shape
      projection =
        linearVector params noise (networkRecurrentOffset shape layer)
          hiddenWidth (3 * hiddenWidth) input
      (candidates , (gates , highways)) =
        splitTriple hiddenWidth projection
      (nextStates , output) =
        minGruForwardUnits previous input candidates gates highways
  in (nextStates ,
      (output , MkMinGruLayerCache layer input previous projection))

minGruLayersForward :
  List ParamState -> NetworkShape -> List Int -> Nat ->
  List (List Int) -> List Int ->
  List (List Int) × (List MinGruLayerCache × List Int)
minGruLayersForward _ _ _ _ [] input = [] , ([] , input)
minGruLayersForward params shape noise layer
  (previous ∷ previousStates) input =
  let (nextState , (output , cache)) =
        minGruLayerForward params shape noise layer previous input
      (nextStates , (caches , finalOutput)) =
        minGruLayersForward params shape noise (suc layer)
          previousStates output
  in (nextState ∷ nextStates , (cache ∷ caches , finalOutput))

{-# COMPILE AGDA2HS minGruLayerForward #-}
{-# COMPILE AGDA2HS minGruLayersForward #-}
minGruInitialStates : NetworkShape -> List (List Int)
minGruInitialStates shape =
  networkReplicateIntList (networkRecurrentLayers shape)
    (listZerosFixed (networkHiddenDim shape))

{-# COMPILE AGDA2HS minGruInitialStates #-}

minGruFrameForwardAfterLayers :
  List Int -> List Int -> EncoderCache ->
  List (List Int) × (List MinGruLayerCache × List Int) ->
  List (List Int) × (MinGruFrameCache × List Int)
minGruFrameForwardAfterLayers observation noise encoderCache
  (nextStates , (layerCaches , output)) =
  (nextStates ,
   (MkMinGruFrameCache (MkMinGruFrame observation noise)
     encoderCache layerCaches , output))

{-# COMPILE AGDA2HS minGruFrameForwardAfterLayers #-}

minGruFrameForwardAfterEncoder :
  List ParamState -> NetworkShape -> List (List Int) ->
  List Int -> List Int -> (List Int × EncoderCache) ->
  List (List Int) × (MinGruFrameCache × List Int)
minGruFrameForwardAfterEncoder params shape previousStates observation noise
  (encoded , encoderCache) =
  minGruFrameForwardAfterLayers observation noise encoderCache
    (minGruLayersForward params shape noise zero previousStates encoded)

{-# COMPILE AGDA2HS minGruFrameForwardAfterEncoder #-}

minGruFrameForward :
  List ParamState -> NetworkShape -> List (List Int) -> MinGruFrame ->
  List (List Int) × (MinGruFrameCache × List Int)
minGruFrameForward params shape previousStates
  (MkMinGruFrame observation noise) =
  minGruFrameForwardAfterEncoder params shape previousStates observation noise
    (encoderForward params shape noise observation)

{-# COMPILE AGDA2HS minGruFrameForward #-}


prependMinGruCache :
  MinGruFrameCache ->
  List (List Int) × (List MinGruFrameCache × List Int) ->
  List (List Int) × (List MinGruFrameCache × List Int)
prependMinGruCache cache (states , (caches , output)) =
  states , (cache ∷ caches , output)

{-# COMPILE AGDA2HS prependMinGruCache #-}

minGruSequenceFromAfter :
  List ParamState -> NetworkShape -> List MinGruFrame ->
  List (List Int) × (MinGruFrameCache × List Int) ->
  List (List Int) × (List MinGruFrameCache × List Int)
minGruSequenceFromAfter params shape []
  (nextStates , (cache , output)) =
  nextStates , (cache ∷ [] , output)
minGruSequenceFromAfter params shape (frame ∷ frames)
  (nextStates , (cache , _)) =
  prependMinGruCache cache
    (minGruSequenceFromAfter params shape frames
      (minGruFrameForward params shape nextStates frame))

{-# COMPILE AGDA2HS minGruSequenceFromAfter #-}

minGruSequenceFrom :
  List ParamState -> NetworkShape -> List (List Int) ->
  List MinGruFrame ->
  List (List Int) × (List MinGruFrameCache × List Int)
minGruSequenceFrom _ _ states [] = states , ([] , [])
minGruSequenceFrom params shape states (frame ∷ frames) =
  minGruSequenceFromAfter params shape frames
    (minGruFrameForward params shape states frame)

{-# COMPILE AGDA2HS minGruSequenceFrom #-}
splitLastMinGruFrame :
  List MinGruFrame -> List MinGruFrame × MinGruFrame
splitLastMinGruFrame [] = [] , MkMinGruFrame [] []
splitLastMinGruFrame (frame ∷ []) = [] , frame
splitLastMinGruFrame (frame ∷ frames) =
  case splitLastMinGruFrame frames of λ where
    (prefix , lastFrame) → (frame ∷ prefix , lastFrame)

reverseMinGruListFrom : ∀ {a : Set} -> List a -> List a -> List a
reverseMinGruListFrom [] reversed = reversed
reverseMinGruListFrom (value ∷ values) reversed =
  reverseMinGruListFrom values (value ∷ reversed)

reverseMinGruList : ∀ {a : Set} -> List a -> List a
reverseMinGruList values = reverseMinGruListFrom values []

minGruDecodeActionsRange :
  List ParamState → NetworkShape → List Int → List Int → Nat →
  ∀ {@0 count : Nat} → NatRangeStream count → List Int
minGruDecodeActionsRange params shape noise output action NatRangeDone = []
minGruDecodeActionsRange params shape noise output action
  (NatRangeYield remaining) =
  linearRow params noise (networkDecoderOffset shape)
    (networkHiddenDim shape) action output ∷
  minGruDecodeActionsRange params shape noise output
    (suc action) (remaining .force)

minGruDecodeActions :
  List ParamState → NetworkShape → List Int → List Int →
  Nat → Nat → List Int
minGruDecodeActions params shape noise output action count =
  minGruDecodeActionsRange params shape noise output action
    (rangeStreamFromList (rangeList count))

minGruSequenceQValues :
  List ParamState -> NetworkShape -> List MinGruFrame ->
  Nat -> Nat -> List Int
minGruSequenceQValues params shape frames firstAction actionCount =
  case minGruSequenceFrom params shape (minGruInitialStates shape) frames of λ where
    (_ , (_ , output)) →
      case splitLastMinGruFrame frames of λ where
        (_ , MkMinGruFrame _ noise) →
          minGruDecodeActions params shape noise output firstAction actionCount

minGruSequenceActorScores :
  List ParamState -> NetworkShape -> List MinGruFrame -> List Int
minGruSequenceActorScores params shape frames =
  minGruSequenceQValues params shape frames zero (networkActionCount shape)

minGruSequenceActionValues :
  List ParamState -> NetworkShape -> List MinGruFrame -> List Int
minGruSequenceActionValues params shape frames =
  minGruSequenceQValues params shape frames
    (networkActionCount shape) (networkActionCount shape)

minGruSequenceQValue :
  List ParamState -> NetworkShape -> List MinGruFrame -> Nat -> Int
minGruSequenceQValue params shape frames action =
  listAtFixed action fixedZero (minGruSequenceActorScores params shape frames)

minGruCellBackwardUnit :
  Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  Int × (Int × (Int × (Int × Int)))
minGruCellBackwardUnit previous input candidatePre gatePre highwayPre
  stateGradient outputGradient =
  split2 dupInt candidatePre (λ candidateValueInput candidateSlopeInput →
  split2 dupInt gatePre (λ gateValueInput gateSlopeInput →
  split2 dupInt highwayPre (λ highwayValueInput highwaySlopeInput →
  split2 dupInt previous (λ previousForState previousForGate →
  split2 dupInt previousForState (λ previousForStateAdd previousForStateSub →
  split2 dupInt candidateValueInput (λ candidateForState candidateForGate →
  split2 dupInt (pufferCandidateSlope candidateSlopeInput)
    (λ candidateSlope _ →
  split2 dupInt (sigmoidAff gateValueInput)
    (λ gateForState gateRest →
  split2 dupInt gateRest (λ gateForPrevious gateForCandidate →
  split2 dupInt (sigmoidSlopeAff gateSlopeInput)
    (λ gateSlope _ →
  split2 dupInt (sigmoidAff highwayValueInput)
    (λ highwayForState highwayForInput →
  split2 dupInt (sigmoidSlopeAff highwaySlopeInput)
    (λ highwaySlope _ →
  split2 dupInt outputGradient (λ outputForState outputRest →
  split2 dupInt outputRest (λ outputForInput outputForHighway →
    let candidate = pufferCandidateAff candidateForState
        nextState =
          fixedAdd previousForStateAdd
            (fixedMul gateForState
              (fixedSub candidate previousForStateSub))
        totalStateGradient =
          fixedAdd stateGradient
            (fixedMul outputForState highwayForState)
        inputGradient =
          fixedMul outputForInput
            (fixedSub fixedOne highwayForInput)
        highwayGradient =
          fixedMul outputForHighway
            (fixedMul (fixedSub nextState input) highwaySlope)
    in split2 dupInt totalStateGradient
         (λ totalForCandidate totalRest →
           split2 dupInt totalRest
             (λ totalForGate totalForPrevious →
               ( fixedMul totalForPrevious
                   (fixedSub fixedOne gateForPrevious)
               , ( inputGradient
                 , ( fixedMul totalForCandidate
                       (fixedMul gateForCandidate candidateSlope)
                   , ( fixedMul totalForGate
                         (fixedMul
                           (fixedSub candidateForGate previousForGate)
                           gateSlope)
                     , highwayGradient )
                   )
                 )
               ))
  )))))))))))))))

minGruCellBackwardUnits :
  List Int -> List Int -> List Int -> List Int -> List Int ->
  List Int -> List Int ->
  List Int × (List Int × (List Int × (List Int × List Int)))
minGruCellBackwardUnits [] _ _ _ _ [] [] =
  [] , ([] , ([] , ([] , [])))
minGruCellBackwardUnits
  (previous ∷ previousStates) (input ∷ inputs)
  (candidatePre ∷ candidatePres) (gatePre ∷ gatePres)
  (highwayPre ∷ highwayPres)
  (stateGradient ∷ stateGradients)
  (outputGradient ∷ outputGradients) =
  let (previousGradient ,
       (inputGradient ,
        (candidateGradient , (gateGradient , highwayGradient)))) =
        minGruCellBackwardUnit previous input candidatePre gatePre highwayPre
          stateGradient outputGradient
      (previousGradients ,
       (inputGradients ,
        (candidateGradients , (gateGradients , highwayGradients)))) =
        minGruCellBackwardUnits previousStates inputs candidatePres gatePres
          highwayPres stateGradients outputGradients
  in ( previousGradient ∷ previousGradients
     , ( inputGradient ∷ inputGradients
       , ( candidateGradient ∷ candidateGradients
         , ( gateGradient ∷ gateGradients
           , highwayGradient ∷ highwayGradients )
         )
       )
     )

minGruCellBackwardUnits _ _ _ _ _ _ _ =
  [] , ([] , ([] , ([] , [])))

minGruLayerBackward :
  List ParamState -> NetworkShape -> List Int -> MinGruLayerCache ->
  List Int -> List Int -> List Int ->
  List Int × (List Int × List Int)
minGruLayerBackward params shape noise
  (MkMinGruLayerCache layer input previous projection)
  stateGradient outputGradient parameterGradient =
  let (candidates , (gates , highways)) =
        splitTriple (networkHiddenDim shape) projection
      (previousGradient ,
       (inputGradient ,
        (candidateGradient , (gateGradient , highwayGradient)))) =
        minGruCellBackwardUnits previous input candidates gates highways
          stateGradient outputGradient
      projectionGradient =
        appendList candidateGradient
          (appendList gateGradient highwayGradient)
      (combinedInputGradient , nextParameterGradient) =
        linearBackward params noise
          (networkRecurrentOffset shape layer)
          (networkHiddenDim shape) zero input projectionGradient
          inputGradient parameterGradient
  in (previousGradient ,
      (combinedInputGradient , nextParameterGradient))

minGruBackwardLayersAfterRecursive :
  List Int -> List (List Int) × (List Int × List Int) ->
  List (List Int) × (List Int × List Int)
minGruBackwardLayersAfterRecursive previousStateGradient
  (previousStateGradients , (encoderGradient , finalParameterGradient)) =
  (previousStateGradient ∷ previousStateGradients ,
    (encoderGradient , finalParameterGradient))

minGruBackwardLayersFrom :
  List ParamState -> NetworkShape -> List Int ->
  List MinGruLayerCache -> List (List Int) -> List Int -> List Int ->
  List (List Int) × (List Int × List Int)
minGruBackwardLayersFrom _ _ _ [] [] outputGradient parameterGradient =
  [] , (outputGradient , parameterGradient)
minGruBackwardLayersFrom params shape noise
  (cache ∷ caches) (stateGradient ∷ stateGradients)
  outputGradient parameterGradient =
  let (previousStateGradient , (inputGradient , nextParameterGradient)) =
        minGruLayerBackward params shape noise cache stateGradient
          outputGradient parameterGradient
      recursiveResult =
        minGruBackwardLayersFrom params shape noise caches stateGradients
          inputGradient nextParameterGradient
  in minGruBackwardLayersAfterRecursive previousStateGradient recursiveResult

minGruBackwardLayersFrom _ _ _ _ _ outputGradient parameterGradient =
  [] , (outputGradient , parameterGradient)

minGruBackwardLayers :
  List ParamState -> NetworkShape -> List Int ->
  List MinGruLayerCache -> List (List Int) -> List Int -> List Int ->
  List (List Int) × (List Int × List Int)
minGruBackwardLayers params shape noise layerCaches stateGradients
  outputGradient parameterGradient =
  case minGruBackwardLayersFrom params shape noise
      (reverseMinGruList layerCaches)
      (reverseMinGruList stateGradients)
      outputGradient parameterGradient of λ where
    (reversedPreviousStateGradients ,
     (encoderGradient , finalParameterGradient)) →
      (reverseMinGruList reversedPreviousStateGradients ,
       (encoderGradient , finalParameterGradient))

minGruFrameBackwardAfterLayers :
  List ParamState -> NetworkShape -> List Int -> EncoderCache ->
  List (List Int) × (List Int × List Int) -> List (List Int) × List Int
minGruFrameBackwardAfterLayers params shape noise encoderCache
  (previousStateGradients , (encoderGradient , nextParameterGradient)) =
  previousStateGradients ,
    encoderBackward params shape noise encoderCache encoderGradient
      nextParameterGradient

minGruFrameBackwardAfterFrame :
  List ParamState -> NetworkShape -> MinGruFrame -> EncoderCache ->
  List MinGruLayerCache -> List (List Int) -> List Int -> List Int ->
  List (List Int) × List Int
minGruFrameBackwardAfterFrame params shape (MkMinGruFrame _ noise)
  encoderCache layerCaches stateGradients outputGradient parameterGradient =
  minGruFrameBackwardAfterLayers params shape noise encoderCache
    (minGruBackwardLayers params shape noise layerCaches stateGradients
      outputGradient parameterGradient)

minGruFrameBackward :
  List ParamState -> NetworkShape -> MinGruFrameCache ->
  List (List Int) -> List Int -> List Int ->
  List (List Int) × List Int
minGruFrameBackward params shape
  (MkMinGruFrameCache frame encoderCache layerCaches)
  stateGradients outputGradient parameterGradient =
  minGruFrameBackwardAfterFrame params shape frame encoderCache
    layerCaches stateGradients outputGradient parameterGradient

minGruBackwardFramesFrom :
  List ParamState -> NetworkShape -> List MinGruFrameCache ->
  List (List Int) -> List Int -> List Int ->
  List (List Int) × List Int
minGruBackwardFramesFrom _ _ [] stateGradients _ parameterGradient =
  stateGradients , parameterGradient
minGruBackwardFramesFrom params shape (cache ∷ caches)
  stateGradients outputGradient parameterGradient =
  case minGruFrameBackward params shape cache stateGradients outputGradient
      parameterGradient of λ where
    (previousStateGradients , nextParameterGradient) →
      minGruBackwardFramesFrom params shape caches previousStateGradients
        (listZerosFixed (networkHiddenDim shape)) nextParameterGradient

minGruBackwardFrames :
  List ParamState -> NetworkShape -> List MinGruFrameCache ->
  List Int -> List Int -> List Int
minGruBackwardFrames params shape frameCaches outputGradient parameterGradient =
  snd
    (minGruBackwardFramesFrom params shape
      (reverseMinGruList frameCaches)
      (minGruInitialStates shape) outputGradient parameterGradient)

minGruSequenceCotangentsAfterDecoder :
  List ParamState -> NetworkShape -> List MinGruFrameCache ->
  List Int × List Int -> List Int
minGruSequenceCotangentsAfterDecoder params shape frameCaches
  (outputGradient , decoderParameterGradient) =
  minGruBackwardFrames params shape frameCaches outputGradient
    decoderParameterGradient

minGruSequenceCotangentsAfterLastFrame :
  List ParamState -> NetworkShape -> List MinGruFrameCache -> List Int ->
  List Int -> List MinGruFrame × MinGruFrame -> List Int
minGruSequenceCotangentsAfterLastFrame params shape frameCaches output
  outputGradient (_ , MkMinGruFrame _ noise) =
  minGruSequenceCotangentsAfterDecoder params shape frameCaches
    (linearBackward params noise (networkDecoderOffset shape)
      (networkHiddenDim shape) zero output outputGradient
      (listZerosFixed (networkHiddenDim shape))
      (listZerosFixed (listLengthNat params)))

minGruSequenceCotangentsAfterForward :
  List ParamState -> NetworkShape -> List MinGruFrame -> List Int ->
  List (List Int) × (List MinGruFrameCache × List Int) -> List Int
minGruSequenceCotangentsAfterForward params shape frames outputGradient
  (_ , (frameCaches , output)) =
  minGruSequenceCotangentsAfterLastFrame params shape frameCaches output
    outputGradient (splitLastMinGruFrame frames)

minGruSequenceCotangents :
  List ParamState -> NetworkShape -> List MinGruFrame -> List Int -> List Int
minGruSequenceCotangents params shape frames outputGradient =
  minGruSequenceCotangentsAfterForward params shape frames outputGradient
    (minGruSequenceFrom params shape (minGruInitialStates shape) frames)

{-# COMPILE AGDA2HS splitLastMinGruFrame #-}
{-# COMPILE AGDA2HS reverseMinGruListFrom #-}
{-# COMPILE AGDA2HS reverseMinGruList #-}
{-# COMPILE AGDA2HS minGruDecodeActionsRange #-}
{-# COMPILE AGDA2HS minGruDecodeActions #-}
{-# COMPILE AGDA2HS minGruSequenceQValue #-}
{-# COMPILE AGDA2HS minGruSequenceQValues #-}
{-# COMPILE AGDA2HS minGruSequenceActorScores #-}
{-# COMPILE AGDA2HS minGruSequenceActionValues #-}
{-# COMPILE AGDA2HS minGruCellBackwardUnit #-}
{-# COMPILE AGDA2HS minGruCellBackwardUnits #-}
{-# COMPILE AGDA2HS minGruLayerBackward #-}
{-# COMPILE AGDA2HS minGruBackwardLayersAfterRecursive #-}
{-# COMPILE AGDA2HS minGruBackwardLayersFrom #-}
{-# COMPILE AGDA2HS minGruBackwardLayers #-}
{-# COMPILE AGDA2HS minGruFrameBackwardAfterLayers #-}
{-# COMPILE AGDA2HS minGruFrameBackwardAfterFrame #-}
{-# COMPILE AGDA2HS minGruFrameBackward #-}
{-# COMPILE AGDA2HS minGruBackwardFramesFrom #-}
{-# COMPILE AGDA2HS minGruBackwardFrames #-}
{-# COMPILE AGDA2HS minGruSequenceCotangentsAfterDecoder #-}
{-# COMPILE AGDA2HS minGruSequenceCotangentsAfterLastFrame #-}
{-# COMPILE AGDA2HS minGruSequenceCotangentsAfterForward #-}
{-# COMPILE AGDA2HS minGruSequenceCotangents #-}

data PolicyAction : Set where
  MkPolicyAction : Nat -> Int -> Int -> PolicyAction

{-# COMPILE AGDA2HS PolicyAction #-}

withPolicyAction :
  ∀ {a : Set} -> PolicyAction -> (Nat -> Int -> Int -> a) -> a
withPolicyAction (MkPolicyAction action score probability) k =
  k action score probability

{-# COMPILE AGDA2HS withPolicyAction #-}

scalePolicyProbabilities : Int -> List Int -> List Int
scalePolicyProbabilities _ [] = []
scalePolicyProbabilities total (p ∷ ps) =
  fixedDiv p total ∷ scalePolicyProbabilities total ps

addPolicyResidual : Int -> List Int -> List Int
addPolicyResidual _ [] = []
addPolicyResidual residual (p ∷ ps) =
  if p > fixedZero then fixedAdd p residual ∷ ps
  else p ∷ addPolicyResidual residual ps

{-# COMPILE AGDA2HS scalePolicyProbabilities #-}
{-# COMPILE AGDA2HS addPolicyResidual #-}

normalizePolicyProbs : List Int -> List Int
normalizePolicyProbs [] = []
normalizePolicyProbs (first ∷ rest) =
  let raw = first ∷ rest
      total = fixedAdd first (listSumFixed rest)
  in if total <= fixedZero
     then fixedOne ∷ listZerosFixed (listLengthNat rest)
     else
       let scaled = scalePolicyProbabilities total raw
           residual = fixedSub fixedOne (listSumFixed scaled)
       in addPolicyResidual residual scaled

{-# COMPILE AGDA2HS normalizePolicyProbs #-}



insertDescFixed : Int -> List Int -> List Int
insertDescFixed value [] = value ∷ []
insertDescFixed value (first ∷ rest) =
  if value > first
  then value ∷ first ∷ rest
  else first ∷ insertDescFixed value rest

sortDescFixed : List Int -> List Int
sortDescFixed [] = []
sortDescFixed (value ∷ values) =
  insertDescFixed value (sortDescFixed values)

sparseThresholdDesc : Int -> Nat -> List Int -> Int
sparseThresholdDesc total support [] =
  if natLeBool 1 support
  then fixedDiv (fixedSub total fixedOne) (natToFixed support)
  else fixedZero
sparseThresholdDesc total support (value ∷ values) =
  let candidate =
        fixedDiv (fixedSub (fixedAdd total value) fixedOne)
          (natToFixed (suc support))
  in if value > candidate
     then sparseThresholdDesc (fixedAdd total value) (suc support) values
     else if natLeBool 1 support
          then fixedDiv (fixedSub total fixedOne) (natToFixed support)
          else fixedZero

sparseRawProbs : Int -> List Int -> List Int
sparseRawProbs _ [] = []
sparseRawProbs threshold (value ∷ values) =
  maxFixed fixedZero (fixedSub value threshold) ∷
  sparseRawProbs threshold values

sparsemaxProbsAff : List Int -> List Int
sparsemaxProbsAff [] = []
sparsemaxProbsAff scores =
  let threshold = sparseThresholdDesc fixedZero 0 (sortDescFixed scores)
  in normalizePolicyProbs (sparseRawProbs threshold scores)

{-# COMPILE AGDA2HS insertDescFixed #-}
{-# COMPILE AGDA2HS sortDescFixed #-}
{-# COMPILE AGDA2HS sparseThresholdDesc #-}
{-# COMPILE AGDA2HS sparseRawProbs #-}
{-# COMPILE AGDA2HS sparsemaxProbsAff #-}

-- Barto actor policy: sparsemax over preferences divided by temperature.
scalePolicyScores : Int -> List Int -> List Int
scalePolicyScores _ [] = []
scalePolicyScores temperature (score ∷ scores) =
  fixedDiv score temperature ∷ scalePolicyScores temperature scores

{-# COMPILE AGDA2HS scalePolicyScores #-}

sparsemaxPolicyAff : Int -> List Int -> List Int
sparsemaxPolicyAff _ [] = []
sparsemaxPolicyAff temperature scores =
  if temperature <= fixedZero
  then sparsemaxProbsAff scores
  else sparsemaxProbsAff (scalePolicyScores temperature scores)

{-# COMPILE AGDA2HS sparsemaxPolicyAff #-}

samplePolicyGo :
  List Int -> List Int -> Nat -> Int -> Int ->
  Int -> Int -> PolicyAction
samplePolicyGo [] [] action _ _ lastScore lastProb =
  MkPolicyAction action lastScore lastProb
samplePolicyGo (score ∷ scores) (prob ∷ probs)
  action uniform cumulative lastScore lastProb =
  let nextCumulative = fixedAdd cumulative prob
  in if uniform < nextCumulative
     then MkPolicyAction action score prob
     else samplePolicyGo scores probs (action + 1)
            uniform nextCumulative score prob
samplePolicyGo _ _ action _ _ lastScore lastProb =
  MkPolicyAction action lastScore lastProb

{-# COMPILE AGDA2HS samplePolicyGo #-}

samplePolicyAff : Int -> List Int -> List Int -> PolicyAction
samplePolicyAff uniform scores probabilities =
  samplePolicyGo scores probabilities 0 uniform
    fixedZero fixedZero fixedZero

{-# COMPILE AGDA2HS samplePolicyAff #-}

probabilitySquares : List Int -> Int
probabilitySquares [] = fixedZero
probabilitySquares (probability ∷ probabilities) =
  fixedAdd (fixedMul probability probability)
    (probabilitySquares probabilities)

{-# COMPILE AGDA2HS probabilitySquares #-}

-- Tsallis-2 regularized state value:
--   V_α(s) = max_p <p,Q(s,.)> + α (1 - ||p||²)
--   p*     = sparsemax(Q(s,.) / (2 α)).
-- α = 1/20 is rounded onto the Q28.36 grid by truncating division; 2α is
-- then defined as exactly 2 · α in raw units, so the value regularizer and
-- the sparsemax score scale stay integer-consistent (0.05 and 0.1 are not
-- dyadic and are never exactly representable in Q28.36).
tsallis2Alpha : Int
tsallis2Alpha = fixedRatio 1 20

tsallis2DoubleAlpha : Int
tsallis2DoubleAlpha = fixedAdd tsallis2Alpha tsallis2Alpha

tsallis2SoftProbabilities : List Int -> List Int
tsallis2SoftProbabilities [] = []
tsallis2SoftProbabilities actionValues =
  sparsemaxProbsAff
    (scaleTsallis2Scores tsallis2DoubleAlpha actionValues)
  where
    scaleTsallis2Scores : Int -> List Int -> List Int
    scaleTsallis2Scores _ [] = []
    scaleTsallis2Scores denominator (value ∷ values) =
      fixedDiv value denominator ∷ scaleTsallis2Scores denominator values

tsallis2Entropy : List Int -> Int
tsallis2Entropy probabilities =
  fixedSub fixedOne (probabilitySquares probabilities)

tsallis2ExpectedValue : List Int -> List Int -> Int
tsallis2ExpectedValue [] _ = fixedZero
tsallis2ExpectedValue _ [] = fixedZero
tsallis2ExpectedValue (probability ∷ probabilities)
  (actionValue ∷ actionValues) =
  fixedAdd (fixedMul probability actionValue)
    (tsallis2ExpectedValue probabilities actionValues)

tsallis2SoftValue : List Int -> Int
tsallis2SoftValue actionValues =
  let probabilities = tsallis2SoftProbabilities actionValues
  in fixedAdd
       (tsallis2ExpectedValue probabilities actionValues)
       (fixedMul tsallis2Alpha (tsallis2Entropy probabilities))

-- Envelope theorem: the Q-gradient of the optimized soft value is p*.
tsallis2SoftCotangent : List Int -> List Int
tsallis2SoftCotangent = tsallis2SoftProbabilities

{-# COMPILE AGDA2HS tsallis2Alpha #-}
{-# COMPILE AGDA2HS tsallis2DoubleAlpha #-}
{-# COMPILE AGDA2HS tsallis2SoftProbabilities #-}
{-# COMPILE AGDA2HS tsallis2Entropy #-}
{-# COMPILE AGDA2HS tsallis2ExpectedValue #-}
{-# COMPILE AGDA2HS tsallis2SoftValue #-}
{-# COMPILE AGDA2HS tsallis2SoftCotangent #-}

-- Barto score-function actor gradient for the sparsemax policy.
-- Piecewise derivative of log(sparsemax(z / temperature)).
-- On support S, p_i = z_i / temperature - threshold and
-- d log p_a / dz_j = (1[a=j] - 1/|S|) / (temperature * p_a)
-- for j in S, with zero derivative outside S.
positiveSupportCount : List Int -> Nat
positiveSupportCount [] = zero
positiveSupportCount (probability ∷ probabilities) =
  if probability > fixedZero
  then suc (positiveSupportCount probabilities)
  else positiveSupportCount probabilities

{-# COMPILE AGDA2HS positiveSupportCount #-}

sparsemaxLogGradientCoordinate :
  Int -> Nat -> Nat -> Int -> Nat -> Int -> Int
sparsemaxLogGradientCoordinate temperature support selected
  selectedProbability index probability =
  if temperature <= fixedZero ||
     selectedProbability <= fixedZero ||
     probability <= fixedZero ||
     natLeBool 1 support == False
  then fixedZero
  else
    let reciprocalSupport =
          fixedDiv fixedOne (natToFixed support)
        centered =
          fixedSub
            (if selected == index then fixedOne else fixedZero)
            reciprocalSupport
        denominator =
          toInteger temperature * toInteger selectedProbability
        numerator =
          toInteger centered * fixedScaleSquared
        rawGradient = quot numerator denominator
    in if rawGradient > fixedMaxInteger
       then Haskell.Prelude.fromInteger fixedMaxInteger
       else if rawGradient < fixedMinInteger
            then Haskell.Prelude.fromInteger fixedMinInteger
            else Haskell.Prelude.fromInteger rawGradient

{-# COMPILE AGDA2HS sparsemaxLogGradientCoordinate #-}

sparsemaxLogGradientFrom :
  Int -> Nat -> Nat -> Int -> Nat -> List Int -> List Int
sparsemaxLogGradientFrom _ _ _ _ _ [] = []
sparsemaxLogGradientFrom temperature support selected selectedProbability index
  (probability ∷ probabilities) =
  sparsemaxLogGradientCoordinate temperature support selected
    selectedProbability index probability ∷
  sparsemaxLogGradientFrom temperature support selected selectedProbability
    (suc index) probabilities

{-# COMPILE AGDA2HS sparsemaxLogGradientFrom #-}

policyLogGradient : Int -> Nat -> Nat -> List Int -> List Int
policyLogGradient temperature selected criticActionCount probabilities =
  let support = positiveSupportCount probabilities
      selectedProbability = listAtFixed selected fixedZero probabilities
      actorGradient =
        sparsemaxLogGradientFrom temperature support selected
          selectedProbability zero probabilities
  in appendList actorGradient (listZerosFixed criticActionCount)

{-# COMPILE AGDA2HS policyLogGradient #-}

initialParamStates : List Int -> List Int -> List ParamState
initialParamStates [] [] = []
initialParamStates (mean ∷ means) (sigma ∷ sigmas) =
  MkParam mean fixedZero fixedZero ∷
  MkParam sigma fixedZero fixedZero ∷
  initialParamStates means sigmas
initialParamStates _ _ = []




{-# COMPILE AGDA2HS initialParamStates #-}

-- SparseInit needs only the native Euclidean quotient/remainder pair.
divMod20 : Nat -> Nat × Nat
divMod20 n = divMod n 20

{-# COMPILE AGDA2HS divMod20 #-}

data SparseMask : Set where
  SparseMaskNil : SparseMask
  SparseMaskDrop : SparseMask -> SparseMask
  SparseMaskKeep : SparseMask -> SparseMask

{-# COMPILE AGDA2HS SparseMask #-}

sparseMaskBits : SparseMask -> List Bool
sparseMaskBits SparseMaskNil = []
sparseMaskBits (SparseMaskDrop mask) = False ∷ sparseMaskBits mask
sparseMaskBits (SparseMaskKeep mask) = True ∷ sparseMaskBits mask

{-# COMPILE AGDA2HS sparseMaskBits #-}

sparseMaskSlots : SparseMask -> Nat
sparseMaskSlots SparseMaskNil = zero
sparseMaskSlots (SparseMaskDrop mask) = suc (sparseMaskSlots mask)
sparseMaskSlots (SparseMaskKeep mask) = suc (sparseMaskSlots mask)

{-# COMPILE AGDA2HS sparseMaskSlots #-}

sparseMaskRetained : SparseMask -> Nat
sparseMaskRetained SparseMaskNil = zero
sparseMaskRetained (SparseMaskDrop mask) = sparseMaskRetained mask
sparseMaskRetained (SparseMaskKeep mask) = suc (sparseMaskRetained mask)

{-# COMPILE AGDA2HS sparseMaskRetained #-}

@0 sparseMaskBitCount : List Bool -> Nat
sparseMaskBitCount [] = zero
sparseMaskBitCount (False ∷ bits) = sparseMaskBitCount bits
sparseMaskBitCount (True ∷ bits) = suc (sparseMaskBitCount bits)

@0 sparseMaskLength :
  (mask : SparseMask) ->
  listLengthNat (sparseMaskBits mask) ≡ sparseMaskSlots mask
sparseMaskLength SparseMaskNil = refl
sparseMaskLength (SparseMaskDrop mask)
  rewrite sparseMaskLength mask = refl
sparseMaskLength (SparseMaskKeep mask)
  rewrite sparseMaskLength mask = refl

@0 sparseMaskCardinality :
  (mask : SparseMask) ->
  sparseMaskBitCount (sparseMaskBits mask) ≡ sparseMaskRetained mask
sparseMaskCardinality SparseMaskNil = refl
sparseMaskCardinality (SparseMaskDrop mask) = sparseMaskCardinality mask
sparseMaskCardinality (SparseMaskKeep mask)
  rewrite sparseMaskCardinality mask = refl

data SparseMaskResult : Set where
  SparseMaskReady : SparseMask -> SparseMaskResult
  SparseMaskUnavailable : SparseMaskResult

{-# COMPILE AGDA2HS SparseMaskResult #-}

sparseMaskDropResult : SparseMaskResult -> SparseMaskResult
sparseMaskDropResult (SparseMaskReady mask) =
  SparseMaskReady (SparseMaskDrop mask)
sparseMaskDropResult SparseMaskUnavailable = SparseMaskUnavailable

sparseMaskKeepResult : SparseMaskResult -> SparseMaskResult
sparseMaskKeepResult (SparseMaskReady mask) =
  SparseMaskReady (SparseMaskKeep mask)
sparseMaskKeepResult SparseMaskUnavailable = SparseMaskUnavailable

{-# COMPILE AGDA2HS sparseMaskDropResult #-}
{-# COMPILE AGDA2HS sparseMaskKeepResult #-}

integerToFixed : Integer -> Int
integerToFixed value =
  Haskell.Prelude.fromInteger (value * fixedScale)

{-# COMPILE AGDA2HS integerToFixed #-}

sparseMaskKeepNextInteger :
  Int -> Nat -> Nat -> Integer -> Integer -> Bool
sparseMaskKeepNextInteger seed layer index slots selected =
  split2 dupInt seed (λ seedForCounter seedForKey →
    let randomUnit =
          philoxFirstUnit seedForCounter (seedForKey + 2654435769)
            layer zero zero index
        threshold =
          fixedDiv (integerToFixed selected) (integerToFixed slots)
    in randomUnit < threshold)

sparseMaskKeepNext : Int -> Nat -> Nat -> Nat -> Nat -> Bool
sparseMaskKeepNext seed layer index slots selected =
  sparseMaskKeepNextInteger seed layer index
    (toInteger slots) (toInteger selected)

{-# COMPILE AGDA2HS sparseMaskKeepNextInteger #-}
{-# COMPILE AGDA2HS sparseMaskKeepNext #-}


sparseMaskWrapResult : Bool -> SparseMaskResult -> SparseMaskResult
sparseMaskWrapResult True result = sparseMaskKeepResult result
sparseMaskWrapResult False result = sparseMaskDropResult result
{-# COMPILE AGDA2HS sparseMaskWrapResult #-}

sparseMaskBuildRange :
  Int → Nat → Nat →
  ∀ {@0 slotCount : Nat} → NatRangeStream slotCount →
  Nat → Integer → Integer → SparseMaskResult
sparseMaskBuildRange seed layer index NatRangeDone
  selectedRemaining _ _ =
  if selectedRemaining == zero
  then SparseMaskReady SparseMaskNil
  else SparseMaskUnavailable
sparseMaskBuildRange seed layer index
  (NatRangeYield slotsTail) selectedRemaining slotsCount selectedCount =
  if selectedRemaining == zero
  then sparseMaskDropResult
    (sparseMaskBuildRange seed layer (suc index) (slotsTail .force)
       zero (slotsCount - 1) selectedCount)
  else
    let slotsRest = slotsTail .force
    in if sparseMaskKeepNextInteger seed layer index slotsCount selectedCount
       then sparseMaskWrapResult True
         (sparseMaskBuildRange seed layer (suc index) slotsRest
            selectedRemaining (slotsCount - 1) (selectedCount - 1))
       else sparseMaskWrapResult False
         (sparseMaskBuildRange seed layer (suc index) slotsRest
            (suc selectedRemaining) (slotsCount - 1) selectedCount)

sparseMaskBuild :
  Int → Nat → Nat → Nat → Nat → SparseMaskResult
sparseMaskBuild seed layer index slots selectedCount =
  sparseMaskBuildRange seed layer index
    (rangeStreamFromList (rangeList slots)) selectedCount
    (toInteger slots) (toInteger selectedCount)

{-# COMPILE AGDA2HS sparseMaskBuildRange #-}
{-# COMPILE AGDA2HS sparseMaskBuild #-}

networkMaskBudgetsFrom : List Nat -> List (Nat × Nat)
networkMaskBudgetsFrom [] = []
networkMaskBudgetsFrom (slots ∷ rest) =
  let floorRetained = fst (divMod20 slots)
      retained = networkMaxNat 1 floorRetained
  in (slots , retained) ∷ networkMaskBudgetsFrom rest

networkMaskBudgets : NetworkShape -> List (Nat × Nat)
networkMaskBudgets shape = networkMaskBudgetsFrom (networkMaskSlots shape)

networkBudgetRetainedCount : List (Nat × Nat) -> Nat
networkBudgetRetainedCount [] = zero
networkBudgetRetainedCount ((_ , retained) ∷ rest) =
  retained + networkBudgetRetainedCount rest

data SparseNetworkMask : Set where
  MkSparseNetworkMask : List SparseMask -> SparseNetworkMask

{-# COMPILE AGDA2HS SparseNetworkMask #-}

data SparseNetworkMaskResult : Set where
  SparseNetworkMaskReady : SparseNetworkMask -> SparseNetworkMaskResult
  SparseNetworkMaskUnavailable : SparseNetworkMaskResult

{-# COMPILE AGDA2HS SparseNetworkMaskResult #-}

sparseNetworkMaskContinue :
  SparseMaskResult -> SparseNetworkMaskResult -> SparseNetworkMaskResult
sparseNetworkMaskContinue (SparseMaskReady mask)
  (SparseNetworkMaskReady (MkSparseNetworkMask masks)) =
  SparseNetworkMaskReady (MkSparseNetworkMask (mask ∷ masks))
sparseNetworkMaskContinue _ _ = SparseNetworkMaskUnavailable

sparseNetworkMaskBuildFrom :
  Int -> Nat -> List (Nat × Nat) -> SparseNetworkMaskResult
sparseNetworkMaskBuildFrom _ _ [] =
  SparseNetworkMaskReady (MkSparseNetworkMask [])
sparseNetworkMaskBuildFrom seed layer ((slots , retained) ∷ groups) =
  sparseNetworkMaskContinue
    (sparseMaskBuild seed layer zero slots retained)
    (sparseNetworkMaskBuildFrom seed (suc layer) groups)

sparseNetworkMaskBuild : Int -> NetworkShape -> SparseNetworkMaskResult
sparseNetworkMaskBuild seed shape =
  sparseNetworkMaskBuildFrom seed zero (networkMaskBudgets shape)

appendMaskBits : List Bool -> List Bool -> List Bool
appendMaskBits = appendList

sparseNetworkMaskBits : SparseNetworkMask -> List Bool
sparseNetworkMaskBits (MkSparseNetworkMask []) = []
sparseNetworkMaskBits (MkSparseNetworkMask (mask ∷ masks)) =
  appendMaskBits (sparseMaskBits mask)
    (sparseNetworkMaskBits (MkSparseNetworkMask masks))

sparseNetworkSlotsFrom : List SparseMask -> Nat
sparseNetworkSlotsFrom [] = zero
sparseNetworkSlotsFrom (mask ∷ masks) =
  sparseMaskSlots mask + sparseNetworkSlotsFrom masks

sparseNetworkSlots : SparseNetworkMask -> Nat
sparseNetworkSlots (MkSparseNetworkMask masks) =
  sparseNetworkSlotsFrom masks

sparseNetworkRetainedFrom : List SparseMask -> Nat
sparseNetworkRetainedFrom [] = zero
sparseNetworkRetainedFrom (mask ∷ masks) =
  sparseMaskRetained mask + sparseNetworkRetainedFrom masks

sparseNetworkRetainedCount : SparseNetworkMask -> Nat
sparseNetworkRetainedCount (MkSparseNetworkMask masks) =
  sparseNetworkRetainedFrom masks

sparseNetworkWeightBits : SparseNetworkMask -> List Bool
sparseNetworkWeightBits = sparseNetworkMaskBits

sparseNetworkParameterBits : SparseNetworkMask -> List Bool
sparseNetworkParameterBits = sparseNetworkMaskBits

sparseNetworkSigmaParameterBits : SparseNetworkMask -> List Bool
sparseNetworkSigmaParameterBits = sparseNetworkMaskBits

{-# COMPILE AGDA2HS networkMaskBudgetsFrom #-}
{-# COMPILE AGDA2HS networkMaskBudgets #-}
{-# COMPILE AGDA2HS networkBudgetRetainedCount #-}
{-# COMPILE AGDA2HS sparseNetworkMaskContinue #-}
{-# COMPILE AGDA2HS sparseNetworkMaskBuildFrom #-}
{-# COMPILE AGDA2HS sparseNetworkMaskBuild #-}
{-# COMPILE AGDA2HS appendMaskBits #-}
{-# COMPILE AGDA2HS sparseNetworkMaskBits #-}
{-# COMPILE AGDA2HS sparseNetworkSlotsFrom #-}
{-# COMPILE AGDA2HS sparseNetworkSlots #-}
{-# COMPILE AGDA2HS sparseNetworkRetainedFrom #-}
{-# COMPILE AGDA2HS sparseNetworkRetainedCount #-}
{-# COMPILE AGDA2HS sparseNetworkWeightBits #-}
{-# COMPILE AGDA2HS sparseNetworkParameterBits #-}
{-# COMPILE AGDA2HS sparseNetworkSigmaParameterBits #-}

applySparseMask : List Bool -> List Int -> List Int
applySparseMask [] [] = []
applySparseMask (True ∷ masks) (weight ∷ weights) =
  weight ∷ applySparseMask masks weights
applySparseMask (False ∷ masks) (_ ∷ weights) =
  fixedZero ∷ applySparseMask masks weights
applySparseMask _ _ = []

{-# COMPILE AGDA2HS applySparseMask #-}

-- LeCun-uniform initialization is evaluated in native Int arithmetic.
uniformInitValue : Int -> Nat -> Nat -> Int
uniformInitValue seed index fanIn =
  split2 dupInt seed (λ seedForCounter seedForKey →
    split2 dupNat fanIn (λ fanInForTest fanInForScale →
      let centered =
            philoxFirstCentered seedForCounter
              (seedForKey + 2654435769) zero zero 701 index
          safeFanIn =
            if natLeBool 1 fanInForTest then fanInForScale else 1
          scale =
            fixedSqrt (fixedDiv (fixedRatio 3 1) (natToFixed safeFanIn))
      in fixedMul centered scale))

matrixMeanValuesFromRange :
  ∀ {@0 count : Nat} →
  NatRangeStream count → AffPair Int (AffPair Nat Nat) → List Int
matrixMeanValuesFromRange NatRangeDone _ = []
matrixMeanValuesFromRange (NatRangeYield remaining)
  (MkAffPair seed (MkAffPair index fanIn)) =
  split2 dupInt seed (λ seedForValue seedForNext →
    split2 dupNat index (λ indexForValue indexForNext →
      split2 dupNat fanIn (λ fanInForValue fanInForNext →
        uniformInitValue seedForValue indexForValue fanInForValue ∷
        matrixMeanValuesFromRange (remaining .force)
          (MkAffPair seedForNext
            (MkAffPair (suc indexForNext) fanInForNext)))))

matrixMeanValuesFromIndices :
  Nat → AffPair Int (AffPair Nat Nat) → List Int
matrixMeanValuesFromIndices count state =
  matrixMeanValuesFromRange (rangeStreamFromList (rangeList count)) state

matrixMeanValuesFrom :
  Int → Nat → Nat → Nat → List Int
matrixMeanValuesFrom seed index fanIn count =
  matrixMeanValuesFromIndices count
    (MkAffPair seed (MkAffPair index fanIn))

{-# COMPILE AGDA2HS matrixMeanValuesFrom #-}

{-# COMPILE AGDA2HS matrixMeanValuesFromRange #-}
{-# COMPILE AGDA2HS matrixMeanValuesFromIndices #-}

networkMeanValuesFrom :
  Int -> Nat -> List Nat -> List Nat -> List Int
networkMeanValuesFrom _ _ [] [] = []
networkMeanValuesFrom seed index (slots ∷ slotGroups) (fanIn ∷ fanIns) =
  split2 dupInt seed (λ seedForMatrix seedForRest →
    split2 dupNat index (λ indexForMatrix indexForRest →
      split2 dupNat slots (λ slotsForMatrix slotsForRest →
        appendList
          (matrixMeanValuesFrom seedForMatrix indexForMatrix
            fanIn slotsForMatrix)
          (networkMeanValuesFrom seedForRest
            (indexForRest + slotsForRest) slotGroups fanIns))))
networkMeanValuesFrom _ _ _ _ = []

{-# COMPILE AGDA2HS networkMeanValuesFrom #-}

networkMeanValues : Int -> NetworkShape -> List Int
networkMeanValues seed shape =
  networkMeanValuesFrom seed zero
    (networkMatrixSlots shape) (networkMatrixFanIns shape)

{-# COMPILE AGDA2HS networkMeanValues #-}

matrixSigmaValues : Int -> Nat -> Nat -> List Int
matrixSigmaValues noiseScale fanIn slots =
  networkReplicate slots
    (fixedDiv noiseScale
      (fixedSqrt (natToFixed (networkMaxNat 1 fanIn))))

{-# COMPILE AGDA2HS matrixSigmaValues #-}

{-
  Only the critic action-value rows have trainable NoisyNet scale parameters.
  The encoder, recurrent trunk, and actor-preference rows have exact zero noise.
-}
networkSigmaValues : Int -> NetworkShape -> List Int
networkSigmaValues noiseScale shape =
  appendList
    (networkReplicate (networkCriticNoisePrefix shape) fixedZero)
    (appendList
      (matrixSigmaValues noiseScale (networkHiddenDim shape)
        (networkActionCount shape))
      (networkReplicate (networkCriticNoiseSuffix shape) fixedZero))

{-# COMPILE AGDA2HS networkSigmaValues #-}

data SparseInitResult : Set where
  SparseInitReady : Model -> SparseInitResult
  SparseInitInvalidShape : SparseInitResult
  SparseInitMaskUnavailable : Nat -> Nat -> SparseInitResult

{-# COMPILE AGDA2HS SparseInitResult #-}

finishSparseInit :
  NetworkShape -> Hyper -> Int -> (total retained : Nat) ->
  SparseNetworkMaskResult -> SparseInitResult
finishSparseInit _ _ _ total retained SparseNetworkMaskUnavailable =
  SparseInitMaskUnavailable total retained
finishSparseInit shape h seed total retained
  (SparseNetworkMaskReady mask) =
  if sparseNetworkSlots mask == total
  then if sparseNetworkRetainedCount mask == retained
       then withHyper h (λ _ _ _ _ _ _ noiseScale ->
         let meanMask = sparseNetworkParameterBits mask
             sigmaMask = sparseNetworkSigmaParameterBits mask
             means = applySparseMask meanMask (networkMeanValues seed shape)
             sigmas = applySparseMask sigmaMask (networkSigmaValues noiseScale shape)
             params = initialParamStates means sigmas
         in SparseInitReady
              (MkModel shape params [] False 0))
       else SparseInitMaskUnavailable total retained
  else SparseInitMaskUnavailable total retained

{-# COMPILE AGDA2HS finishSparseInit #-}

initModel : NetworkShape -> Hyper -> Int -> SparseInitResult
initModel shape h seed =
  if networkShapeValid shape
  then finishSparseInit shape h seed
         (networkWeightCount shape)
         (networkBudgetRetainedCount (networkMaskBudgets shape))
         (sparseNetworkMaskBuild seed shape)
  else SparseInitInvalidShape

{-# COMPILE AGDA2HS initModel #-}

{-# COMPILE AGDA2HS uniformInitValue #-}

bartoActorCriticTraceParams :
  Int -> Int -> List ParamState ->
  List Int -> List Int -> List ParamState
bartoActorCriticTraceParams _ _ [] _ _ = []
bartoActorCriticTraceParams _ _ (_ ∷ _) [] _ = []
bartoActorCriticTraceParams _ _ (_ ∷ _) (_ ∷ _) [] = []
bartoActorCriticTraceParams actorGammaLambda criticGammaLambda
  (parameter ∷ parameters)
  (actorGradient ∷ actorGradients)
  (criticGradient ∷ criticGradients) =
  withParam parameter (λ weight actorTrace criticTrace →
    MkParam weight
      (fixedAdd (fixedMul actorGammaLambda actorTrace) actorGradient)
      (fixedAdd (fixedMul criticGammaLambda criticTrace) criticGradient) ∷
    bartoActorCriticTraceParams actorGammaLambda criticGammaLambda
      parameters actorGradients criticGradients)

{-# COMPILE AGDA2HS bartoActorCriticTraceParams #-}

bartoActorCriticDirection : Int -> List ParamState -> List Int
bartoActorCriticDirection _ [] = []
bartoActorCriticDirection delta (parameter ∷ parameters) =
  withParam parameter (λ _ actorTrace criticTrace →
    fixedMul delta (fixedAdd actorTrace criticTrace) ∷
    bartoActorCriticDirection delta parameters)

{-# COMPILE AGDA2HS bartoActorCriticDirection #-}

clearActorCriticTraces : List ParamState -> List ParamState
clearActorCriticTraces [] = []
clearActorCriticTraces (parameter ∷ parameters) =
  withParam parameter (λ weight _ _ →
    MkParam weight fixedZero fixedZero ∷
      clearActorCriticTraces parameters)

{-# COMPILE AGDA2HS clearActorCriticTraces #-}

{-
  Policy action sampling retains its antithetic Philox uniform. This stream
  belongs to the policy, not to the deterministic optimizer.
-}
antitheticUnitFixed : Int -> Int
antitheticUnitFixed raw = fixedSub (fixedSub fixedOne 16) raw

{-# COMPILE AGDA2HS antitheticUnitFixed #-}

uniformForPolicy : Int -> Int -> Nat -> Nat -> Nat -> Int
uniformForPolicy key0 key1 episode stepIndex site =
  antitheticUnitFixed
    (philoxFirstUnit key0 key1 episode stepIndex (site + 99) 0)

{-# COMPILE AGDA2HS uniformForPolicy #-}

{-
  True-online Dutch traces for the incremental actor-critic step. The
  classic accumulating (Barto) trace e <- yl*e + g is corrected by the
  Dutch term -yl*(g . e)*g, computed from the global inner products
  g . e over the whole parameter vector. One affine pass packs each
  parameter with its two gradient components while accumulating the
  inner products; a second pass applies the global correction, so every
  gradient, trace and parameter is consumed exactly once. The parameter
  update keeps the decoupled-weight-decay direction: the value-side
  true-online correction a*(v_old(s) - v_new(s))*g is exact only for a
  linear critic, and the minGRU soft critic is nonlinear.
-}
dutchTraceBuild :
  Int -> Int -> List ParamState -> List Int -> List Int ->
  List (ParamState × (Int × Int)) × (Int × Int)
dutchTraceBuild actorGammaLambda criticGammaLambda [] _ _ =
  [] , (fixedZero , fixedZero)
dutchTraceBuild _ _ (_ ∷ _) [] _ =
  [] , (fixedZero , fixedZero)
dutchTraceBuild _ _ (_ ∷ _) (_ ∷ _) [] =
  [] , (fixedZero , fixedZero)
dutchTraceBuild actorGammaLambda criticGammaLambda
  (parameter ∷ parameters)
  (actorGrad ∷ actorGrads) (criticGrad ∷ criticGrads) =
  withParam parameter (λ weight actorTrace criticTrace →
    split2 dupInt actorTrace (λ actorTraceForTrace actorTraceForDot →
      split2 dupInt criticTrace (λ criticTraceForTrace criticTraceForDot →
        withPair
          (dutchTraceBuild actorGammaLambda criticGammaLambda
             parameters actorGrads criticGrads)
          (λ packed dots →
            withPair dots (λ actorDotRest criticDotRest →
              ( ( MkParam weight
                  (fixedAdd
                     (fixedMul actorGammaLambda actorTraceForTrace) actorGrad)
                  (fixedAdd
                     (fixedMul criticGammaLambda criticTraceForTrace) criticGrad)
                , (actorGrad , criticGrad)
                ) ∷ packed
              , ( fixedAdd actorDotRest (fixedMul actorGrad actorTraceForDot)
                , fixedAdd criticDotRest (fixedMul criticGrad criticTraceForDot)
                ) ))))))

dutchTraceApply :
  Int -> Int -> Int -> Int ->
  List (ParamState × (Int × Int)) -> List ParamState
dutchTraceApply _ _ _ _ [] = []
dutchTraceApply actorGammaLambda criticGammaLambda actorDot criticDot
  ((parameter , (actorGrad , criticGrad)) ∷ packed) =
  withParam parameter (λ weight actorTrace criticTrace →
    MkParam weight
      (fixedSub actorTrace
        (fixedMul actorGammaLambda (fixedMul actorDot actorGrad)))
      (fixedSub criticTrace
        (fixedMul criticGammaLambda (fixedMul criticDot criticGrad)))
      ∷ dutchTraceApply actorGammaLambda criticGammaLambda
          actorDot criticDot packed)

{-# COMPILE AGDA2HS dutchTraceBuild #-}
{-# COMPILE AGDA2HS dutchTraceApply #-}

updateBartoActorCriticTransition :
  Hyper -> Int -> Int -> Int ->
  List Int -> List Int -> List ParamState -> List ParamState
updateBartoActorCriticTransition h reward currentSoftValue nextSoftValue
  actorGradient criticGradient parameters =
  withHyper h
    (λ gamma actorLambda criticLambda _ learningRate l2Decay _ →
      split2 dupInt gamma (λ gammaForDelta gammaForTrace →
        split2 dupInt gammaForTrace (λ gammaForActor gammaForCritic →
          let delta =
                fixedSub
                  (fixedAdd reward (fixedMul gammaForDelta nextSoftValue))
                  currentSoftValue
              actorGammaLambda = fixedMul gammaForActor actorLambda
              criticGammaLambda = fixedMul gammaForCritic criticLambda
          in split2 dupInt actorGammaLambda
               (λ actorGammaLambdaForBuild actorGammaLambdaForApply →
                 split2 dupInt criticGammaLambda
                   (λ criticGammaLambdaForBuild criticGammaLambdaForApply →
                     withPair
                       (dutchTraceBuild actorGammaLambdaForBuild
                          criticGammaLambdaForBuild
                          parameters actorGradient criticGradient)
                       (λ packed dots →
                         withPair dots (λ actorDot criticDot →
                           split2 dupParamStates
                             (dutchTraceApply actorGammaLambdaForApply
                                criticGammaLambdaForApply
                                actorDot criticDot packed)
                             (λ tracesForDirection tracesForUpdate →
                               sgdDecoupledWeightDecayStream learningRate l2Decay
                                 tracesForUpdate
                                 (bartoActorCriticDirection delta tracesForDirection)))))))))

{-# COMPILE AGDA2HS updateBartoActorCriticTransition #-}

stepModelTerminal :
  Hyper -> Model -> Int -> ModelStepResult
stepModelTerminal h
  (MkModel shape params history True previousAction) reward =
  let actionCount = networkActionCount shape
      actorScores = minGruSequenceActorScores params shape history
      actorProbabilities =
        sparsemaxPolicyAff (withHyper h (λ _ _ _ tau _ _ _ → tau)) actorScores
      criticActionValues = minGruSequenceActionValues params shape history
      currentSoftValue = tsallis2SoftValue criticActionValues
      actorGradient =
        minGruSequenceCotangents params shape history
          (policyLogGradient
            (withHyper h (λ _ _ _ tau _ _ _ → tau))
            previousAction actionCount actorProbabilities)
      criticGradient =
        minGruSequenceCotangents params shape history
          (appendList (listZerosFixed actionCount)
            (tsallis2SoftCotangent criticActionValues))
      paramsUpdated =
        updateBartoActorCriticTransition h reward currentSoftValue fixedZero
          actorGradient criticGradient params
  in ModelStepReady
       (MkModel shape (clearActorCriticTraces paramsUpdated) [] False 0)
stepModelTerminal _
  (MkModel shape params _ False _) _ =
  ModelStepReady
    (MkModel shape (clearActorCriticTraces params) [] False 0)

{-# COMPILE AGDA2HS stepModelTerminal #-}

updatePendingActorCritic :
  Hyper -> Int -> NetworkShape -> List ParamState -> List MinGruFrame ->
  Nat -> Int -> List ParamState
updatePendingActorCritic h reward shape params history previousAction nextSoftValue =
  let actionCount = networkActionCount shape
      actorScores = minGruSequenceActorScores params shape history
      actorProbabilities =
        sparsemaxPolicyAff (withHyper h (λ _ _ _ tau _ _ _ → tau)) actorScores
      criticActionValues = minGruSequenceActionValues params shape history
      currentSoftValue = tsallis2SoftValue criticActionValues
      actorGradient =
        minGruSequenceCotangents params shape history
          (policyLogGradient
            (withHyper h (λ _ _ _ tau _ _ _ → tau))
            previousAction actionCount actorProbabilities)
      criticGradient =
        minGruSequenceCotangents params shape history
          (appendList (listZerosFixed actionCount)
            (tsallis2SoftCotangent criticActionValues))
  in updateBartoActorCriticTransition h reward currentSoftValue nextSoftValue
       actorGradient criticGradient params

{-# COMPILE AGDA2HS updatePendingActorCritic #-}

stepModelNonterminalAfterHyper :
  Hyper -> Int -> Int -> Nat -> Nat -> Nat ->
  List Int -> Int ->
  NetworkShape -> List ParamState -> List MinGruFrame ->
  Bool -> Nat -> ModelStepResult
stepModelNonterminalAfterHyper h key0 key1 episode stepIndex noiseSite
  observation reward shape params history hasPending previousAction =
  let noiseVector =
        modelNoiseVector key0 key1 episode zero noiseSite shape
      frame = MkMinGruFrame observation noiseVector
      historyNow = appendList history (frame ∷ [])
      nextSoftValue =
        tsallis2SoftValue
          (minGruSequenceActionValues params shape historyNow)
      paramsNext =
        if hasPending
        then updatePendingActorCritic h reward shape params history
               previousAction nextSoftValue
        else params
      scores = minGruSequenceActorScores paramsNext shape historyNow
      probabilities =
        sparsemaxPolicyAff
          (withHyper h (λ _ _ _ tau _ _ _ → tau)) scores
      uniform = uniformForPolicy key0 key1 episode stepIndex noiseSite
      sampled = samplePolicyAff uniform scores probabilities
  in withPolicyAction sampled (λ action _ _ →
       ModelStepReady
         (MkModel shape paramsNext historyNow True action))

{-# COMPILE AGDA2HS stepModelNonterminalAfterHyper #-}

stepModelNonterminalAfterModel :
  Hyper -> Int -> Int -> Nat -> Nat -> Nat ->
  List Int -> Int ->
  NetworkShape -> List ParamState -> List MinGruFrame ->
  Bool -> Nat -> ModelStepResult
stepModelNonterminalAfterModel h key0 key1 episode stepIndex noiseSite
  observation reward shape params history hasPending previousAction =
  stepModelNonterminalAfterHyper h key0 key1 episode stepIndex noiseSite
    observation reward shape params history hasPending previousAction

{-# COMPILE AGDA2HS stepModelNonterminalAfterModel #-}

stepModelNonterminal :
  Hyper -> Model -> Int -> Int -> Nat -> Nat -> Nat ->
  List Int -> Int -> ModelStepResult
stepModelNonterminal h
  (MkModel shape params history hasPending previousAction)
  key0 key1 episode stepIndex noiseSite observation reward =
  let expected = networkObservationDim shape
      actual = listLengthNat observation
  in if actual == expected then
       stepModelNonterminalAfterModel h key0 key1 episode stepIndex
         noiseSite observation reward shape params history
         hasPending previousAction
     else ModelStepObservationSizeMismatch expected actual

{-# COMPILE AGDA2HS stepModelNonterminal #-}



stepModelRaw :
  Hyper -> Model ->
  Int -> Int -> Nat -> Nat -> Nat ->
  List Int -> Int ->
  Bool -> ModelStepResult
stepModelRaw h model key0 key1 episode stepIndex noiseSite
  observation reward True =
  stepModelTerminal h model reward
stepModelRaw h model key0 key1 episode stepIndex noiseSite
  observation reward False =
  stepModelNonterminal h model key0 key1 episode stepIndex noiseSite
    observation reward

{-# COMPILE AGDA2HS stepModelRaw #-}


stepModelConnected :
  (@0 semantics : CanonicalLearnerSemantics) ->
  Hyper ->
  Int -> Int -> Nat -> Nat -> Nat ->
  List Int -> Int ->
  Bool -> Model -> ModelStepResult
stepModelConnected _ h key0 key1 episode stepIndex noiseSite
  observation reward terminal model =
  stepModelRaw h model key0 key1 episode stepIndex noiseSite
    observation reward terminal

stepModelConnectedCRN :
  (@0 semantics : CanonicalLearnerSemantics) ->
  Hyper ->
  Int -> Int -> Nat -> Nat -> Nat ->
  List Int -> Int ->
  Bool -> Model -> ModelStepResult
stepModelConnectedCRN = stepModelConnected

{-# COMPILE AGDA2HS stepModelConnected #-}

{-# COMPILE AGDA2HS stepModelConnectedCRN #-}

record BendManifest : Set where
  no-eta-equality
  constructor mkBendManifest
  field
    runtimeRoots : List Name
    reusableDataTypes : List Name
    cotangentRoots : List Name
    trustedAxioms : List Name
    trustedMetatheoryAxioms : List Name
    trustedPrimitives : List Name
    trustedInstances : List Name
    trustedUniverses : List Name
    erasedConstraints : List Name
    rewriteRules : List Name
    metatheorySymbols : List Name
    copyPolicy : List (Name × Name)

open BendManifest public

record BendFunctionCertificate : Set where
  no-eta-equality
  constructor mkBendFunctionCertificate
  field
    @0 certifiedFunction : Name
    @0 certifiedAffineUse :
      Exists (List Occur) (\ us -> ctxFromOccs us ⊢ :- (○ tensorOfOccs us))

record BendCertificate : Set where
  no-eta-equality
  constructor mkBendCertificate
  field
    @0 certifiedRoots : List BendFunctionCertificate
    @0 certifiedRuntimeClosure : List Name
    @0 certifiedCotangentClosure : List Name
    @0 certifiedRewriteRules : List Name
    @0 certifiedMetatheoryAxioms : List Name
    @0 certifiedMetatheorySymbols : List Name


learnerBendManifest : BendManifest
learnerBendManifest = record
  { runtimeRoots =
      quote initModel
      ∷ quote stepModelConnectedCRN
      ∷ quote modelAction
      ∷ quote modelSelectedWeights
      ∷ []
  ; reusableDataTypes =
      -- Immutable Data values are reusable; type parameters must also be Data.
      quote Int
      ∷ quote Bool
      ∷ quote Integer
      ∷ quote Nat
      ∷ quote Word
      ∷ quote NatRangeStream
      ∷ quote BitOperation
      ∷ quote ⊤
      ∷ quote ⊥
      ∷ quote List
      ∷ quote _×_
      ∷ quote AffPair
      ∷ quote Hyper
      ∷ quote NetworkShape
      ∷ quote ParamState
      ∷ quote Model
      ∷ quote ModelStepResult
      ∷ quote MinGruFrame
      ∷ quote PolicyAction
      ∷ quote SparseMask
      ∷ quote SparseMaskResult
      ∷ quote SparseNetworkMask
      ∷ quote SparseNetworkMaskResult
      ∷ quote SparseInitResult
      ∷ quote PufferEntityCache
      ∷ quote EncoderCache
      ∷ quote MinGruLayerCache
      ∷ quote MinGruFrameCache
      ∷ []
  ; cotangentRoots =
      quote minGruSequenceCotangents
      ∷ quote pufferEncoderCotangents
      ∷ []
  ; trustedAxioms = []
  ; trustedMetatheoryAxioms =
        quote smnOnCodes
      ∷ []
  ; trustedPrimitives =
      quote Haskell.Prelude.Num._+_
      ∷ quote Haskell.Prelude.Num._-_
      ∷ quote Haskell.Prelude.Num._*_
      ∷ quote Haskell.Prelude.Eq._==_
      ∷ quote Haskell.Prelude.Ord._<_
      ∷ quote Haskell.Prelude.Ord._>_
      ∷ quote Haskell.Prelude.Ord._<=_
       ∷ quote Haskell.Prelude.Integral.quot
       ∷ quote Haskell.Prelude.Integral.div
       ∷ quote Haskell.Prelude.Integral.mod
       ∷ quote Haskell.Prelude.Integral.divMod
       ∷ quote Haskell.Prelude.Integral.toInteger
       ∷ quote if_then_else_
       ∷ quote Haskell.Prelude.Number.fromNat
      ∷ quote Haskell.Prelude.Num.fromInteger
       -- Philox retains the local native-word xor adapter.
      ∷ quote xorWord32
      -- Agda2HS's sized Thunk is an unboxed coinductive runtime primitive.
      ∷ quote Haskell.Prim.Thunk.Thunk
      ∷ quote Haskell.Prim.Thunk.delay
      ∷ quote Haskell.Prim.Thunk.force
      ∷ []

  ; trustedInstances =
      -- Existing Haskell class interfaces and their native dictionaries;
      -- these are compiler-managed constraints, not learner runtime records.
      quote Num
      ∷ quote Eq
      ∷ quote Ord
      ∷ quote Ordering
      ∷ quote Haskell.Prelude.iNumNat
      ∷ quote Haskell.Prelude.iNumberNat
      ∷ quote Haskell.Prelude.iIntegralNat
      ∷ quote Haskell.Prelude.iNumberInteger
      ∷ quote Haskell.Prelude.iEqInteger
      ∷ quote Haskell.Prelude.iEqNat
      ∷ quote Haskell.Prelude.iEqBool
      ∷ quote Haskell.Prelude.iOrdNat
      ∷ quote Haskell.Prelude.iNumInt
      ∷ quote Haskell.Prelude.iNumberInt
      ∷ quote Haskell.Prelude.iEqInt
      ∷ quote Haskell.Prelude.iOrdInt
       ∷ quote Haskell.Prelude.iIntegralInt
       ∷ quote Haskell.Prelude.iIntegralInteger
       ∷ quote Haskell.Prelude.iNumInteger
       ∷ quote Haskell.Prelude.iOrdInteger
       ∷ quote Haskell.Prelude.iIntegralWord
       ∷ quote Haskell.Prelude.iNumWord
       ∷ []

  ; trustedUniverses =
      quote Agda.Primitive.lzero
      ∷ quote Agda.Primitive.lsuc
      ∷ quote Agda.Primitive._⊔_
      ∷ []
  ; erasedConstraints =
      quote IsTrue
      ∷ []
  ; rewriteRules =
      quote qStepZero
      ∷ quote qStepSmnRule
      ∷ []
  ; metatheorySymbols =
        quote wordBitwise
      ∷ quote integerLog2Kernel
      ∷ quote integerLog2
      ∷ quote fixedLogPositiveFromLog2
      ∷ quote fixedLogPositive
      ∷ quote SMNOnCodes
      ∷ quote smnOnCodes
      ∷ quote qStep
      ∷ quote qSmn
      ∷ quote qPair
      ∷ quote RunsTo
      ∷ quote qStepSmn
      ∷ quote canonicalLearnerSemantics
      ∷ quote ddcNat
      ∷ quote Squash
      ∷ quote squash
      ∷ quote KleeneTrace
      ∷ quote CT
      ∷ quote MLTTSort
      ∷ quote mlSet
      ∷ quote MLTTTerm
      ∷ quote mlRel
      ∷ quote mlSort
      ∷ quote mlProd
      ∷ quote mlLambda
      ∷ quote mlApp
      ∷ quote mlNatTy
      ∷ quote mlZero
      ∷ quote mlSucc
      ∷ quote mlNatElim
      ∷ quote mlEmptyTy
      ∷ quote mlEmptyElim
      ∷ quote mlSigma
      ∷ quote mlPair
      ∷ quote mlFst
      ∷ quote mlSnd
      ∷ quote mlId
      ∷ quote mlRefl
      ∷ quote mlIdElim
      ∷ quote mlQuote
      ∷ quote mlStep
      ∷ quote mlReflect
      ∷ quote mlUpRen
      ∷ quote mlRename
      ∷ quote mlShift
      ∷ quote mlClosedn
      ∷ quote mlIsNf
      ∷ quote mlPairCode
      ∷ quote mlCode1
      ∷ quote mlCode2
      ∷ quote mlCode3
      ∷ quote mlCode4
      ∷ quote mlCode6
      ∷ quote mlEncode
      ∷ quote mlNumeral
      ∷ quote MLTTNatView
      ∷ quote mlNotNumeral
      ∷ quote mlNumeralValue
      ∷ quote mlViewNat
      ∷ quote mlErase
      ∷ quote mlQuoteKernel
      ∷ quote mlQuoteClosedDnfRule
      ∷ quote mlQuoteOpenStuck
      ∷ quote mlQuoteRedexStuck
      ∷ quote mlQuoteErasesLambdaAnnotation
      ∷ quote mlQuoteErasesPairAnnotations
      ∷ quote MLTTKleeneRun
      ∷ quote mkMLTTKleeneRun
      ∷ quote MLTTKleeneRun.mlRunFuel
      ∷ quote MLTTKleeneRun.mlRunOutput
      ∷ quote MLTTKleeneRun.mlRunEvidence
      ∷ quote MLTTOption
      ∷ quote mlNone
      ∷ quote mlSome
      ∷ quote mlFindKleeneRun
      ∷ quote mlNoRunBeforeFirstStep
      ∷ quote mlPartialNatType
      ∷ quote mlTAnd
      ∷ quote mlIsValue
      ∷ quote mlIsNil
      ∷ quote mlShiftPartial
      ∷ quote mlKleeneEvalType
      ∷ quote mlQEvalType
      ∷ quote mlQEvalTerm
      ∷ quote mlStepReady
      ∷ quote mlStepKernel
      ∷ quote mlStepKernelSearch
      ∷ quote mlReflectKernel
      ∷ quote mlReflectKernelSearch
      ∷ quote MLTTProgramRealizes
      ∷ quote MLTTProgramRealizes.mlProgramClosed
      ∷ quote MLTTProgramRealizes.mlProgramDnf
      ∷ quote MLTTProgramRealizes.mlProgramRuns
      ∷ quote mlttProgramCT
      ∷ []
  ; copyPolicy =
      (quote split2 , quote dupInt)
      ∷ (quote split2 , quote dupInteger)
      ∷ (quote split2 , quote dupNat)
      ∷ (quote split2 , quote dupBool)
      ∷ (quote split2 , quote dupParamStates)
      ∷ []
  }
{-
  ============================================================================
  SECTION I.B. METAPROGRAMMING CLOSURE
  Reflection's quoted runtime registry follows declarations it certifies; this
  is the closing block of the single metatheory + metaprogramming section.
  ============================================================================
-}

module ReflectionAudit where

  infixl 1 _>>=TC_ _>>TC_

  _>>=TC_ : ∀ {a b : Set} -> TC a -> (a -> TC b) -> TC b
  _>>=TC_ = bindTC

  _>>TC_ : ∀ {a b : Set} -> TC a -> TC b -> TC b
  m >>TC n = m >>=TC (\ _ -> n)

  appendNames : List Name -> List Name -> List Name
  appendNames [] ys = ys
  appendNames (x ∷ xs) ys = x ∷ appendNames xs ys

  nameMember : Name -> List Name -> Bool
  nameMember _ [] = False
  nameMember x (y ∷ ys) = primQNameEquality x y || nameMember x ys

  removeName : Name -> List Name -> List Name
  removeName _ [] = []
  removeName x (y ∷ ys) =
    if primQNameEquality x y then removeName x ys else y ∷ removeName x ys

  appendNats : List Nat -> List Nat -> List Nat
  appendNats [] ys = ys
  appendNats (x ∷ xs) ys = x ∷ appendNats xs ys

  copyBoundaryMember : Name -> List (Name × Name) -> Bool
  copyBoundaryMember _ [] = False
  copyBoundaryMember owner ((boundary , _) ∷ policies) =
    primQNameEquality owner boundary || copyBoundaryMember owner policies

  rawCopyMember : Name -> List (Name × Name) -> Bool
  rawCopyMember _ [] = False
  rawCopyMember raw ((_ , candidate) ∷ policies) =
    primQNameEquality raw candidate || rawCopyMember raw policies

  copyAdapterNames : List (Name × Name) -> List Name
  copyAdapterNames [] = []
  copyAdapterNames ((_ , adapter) ∷ policies) =
    adapter ∷ copyAdapterNames policies


  isQuantityRuntime : Quantity -> Bool
  isQuantityRuntime quantity-0 = False
  isQuantityRuntime quantity-ω = True

  isSortOrLevel : Term -> Bool
  isSortOrLevel (agda-sort _) = True
  isSortOrLevel (def nm es) =
    primQNameEquality nm (quote Agda.Primitive.Level) ||
    nameMember nm (trustedUniverses learnerBendManifest)
  isSortOrLevel _ = False

  isErasedArgInfo : ArgInfo -> Bool
  isErasedArgInfo (arg-info _ (modality Refl.irrelevant _)) = True
  isErasedArgInfo (arg-info _ (modality relevant q)) =
    not (isQuantityRuntime q)

  isErasedDomain : Arg Refl.Type -> Bool
  isErasedDomain (arg info _) = isErasedArgInfo info

  isRuntimeArg : ArgInfo -> Bool
  isRuntimeArg (arg-info _ (modality relevant quantity-ω)) = True
  isRuntimeArg _ = False

  isVisibleArg : ArgInfo -> Bool
  isVisibleArg (arg-info visible _)   = True
  isVisibleArg (arg-info hidden _)    = False
  isVisibleArg (arg-info instance′ _) = False

  smallNatEq : Nat -> Nat -> Bool
  smallNatEq zero zero = True
  smallNatEq zero (suc _) = False
  smallNatEq (suc _) zero = False
  smallNatEq (suc x) (suc y) = smallNatEq x y

  smallNatMember : Nat -> List Nat -> Bool
  smallNatMember _ [] = False
  smallNatMember x (y ∷ ys) = smallNatEq x y || smallNatMember x ys

  smallShiftIndices : List Nat -> List Nat
  smallShiftIndices [] = []
  smallShiftIndices (x ∷ xs) = suc x ∷ smallShiftIndices xs

  smallReverseAcc : ∀ {A : Set} -> List A -> List A -> List A
  smallReverseAcc acc [] = acc
  smallReverseAcc acc (x ∷ xs) = smallReverseAcc (x ∷ acc) xs

  smallReverse : ∀ {A : Set} -> List A -> List A
  smallReverse xs = smallReverseAcc [] xs

  -- A type-free syntax tree is reusable only when each named type head
  -- belongs to the closed Data/runtime-interface manifest.
  isAllowedSmallTypeHead : Name -> Bool
  isAllowedSmallTypeHead nm =
    nameMember nm (reusableDataTypes learnerBendManifest) ||
    nameMember nm (trustedPrimitives learnerBendManifest) ||
    nameMember nm (trustedInstances learnerBendManifest) ||
    nameMember nm (trustedUniverses learnerBendManifest) ||
    primQNameEquality nm (quote Level)

  {-
    One hereditary occurrence scan defines the small/big frontier. Every
    Set/Type sort is the same frontier, independent of universe index and
    binder quantity. Prop and PropLit remain in the erased proof layer.
    A variable is large exactly when its binder domain crossed that frontier.
  -}
  typeSortContainsType : Refl.Sort -> Bool
  typeSortContainsType (Refl.set _) = True
  typeSortContainsType (Refl.lit _) = True
  typeSortContainsType (Refl.inf _) = True
  typeSortContainsType (Refl.prop _) = False
  typeSortContainsType (Refl.propLit _) = False
  typeSortContainsType _ = True

  mutual
    typeContainsTypeIn : List Nat -> Term -> Bool
    typeContainsTypeIn largeVars (var index args) =
      smallNatMember index largeVars ||
      typeContainsTypeArgsIn largeVars args
    typeContainsTypeIn largeVars (def nm args) =
      not (isAllowedSmallTypeHead nm) ||
      (if primQNameEquality nm (quote Haskell.Prim.Thunk.Thunk)
        then typeContainsThunkArgs largeVars args
        else typeContainsTypeArgsIn largeVars args)
    typeContainsTypeIn largeVars (con _ args) =
      typeContainsTypeArgsIn largeVars args
    typeContainsTypeIn largeVars
      (Refl.pi (arg _ dom) (Refl.abs _ cod)) =
        let domainBig = typeContainsTypeIn largeVars dom
            large′ =
              if domainBig then zero ∷ smallShiftIndices largeVars
              else smallShiftIndices largeVars
        in domainBig || typeContainsTypeIn large′ cod
    -- Reflection omits Term.lam's binder domain. Outside the pinned
    -- Thunk-family exception below, its unknown domain is conservatively Big.
    typeContainsTypeIn _ (lam _ _) = True
    typeContainsTypeIn _ (pat-lam _ _) = True
    typeContainsTypeIn _ (agda-sort sort) =
      typeSortContainsType sort
    typeContainsTypeIn _ (lit _) = False
    typeContainsTypeIn _ (meta _ _) = True
    typeContainsTypeIn _ unknown = True

    typeContainsTypeArgsIn : List Nat -> List (Arg Term) -> Bool
    typeContainsThunkArgs : List Nat -> List (Arg Term) -> Bool
    typeContainsTypeArgsIn _ [] = False
    typeContainsTypeArgsIn largeVars (arg _ term ∷ args) =
      typeContainsTypeIn largeVars term ||
      typeContainsTypeArgsIn largeVars args

    -- Pinned Haskell.Prim.Thunk.Thunk has family parameter
    -- (a : @0 Size → Type ℓ). Reflection omits its known-erased Size domain.
    -- Scope this Small-binder interpretation to that exact trusted type head.
    typeContainsThunkArgs _ [] = False
    typeContainsThunkArgs largeVars
      (arg info (lam _ (Refl.abs _ body)) ∷ args) =
        if isErasedArgInfo info
          then typeContainsThunkArgs largeVars args
          else typeContainsTypeIn (smallShiftIndices largeVars) body ||
               typeContainsThunkArgs largeVars args
    typeContainsThunkArgs largeVars (arg info term ∷ args) =
      if isErasedArgInfo info
        then typeContainsThunkArgs largeVars args
        else typeContainsTypeIn largeVars term ||
             typeContainsThunkArgs largeVars args

  isCopyableDataTypeIn : List Nat -> Term -> Bool
  isCopyableDataTypeIn largeVars ty =
    not (typeContainsTypeIn largeVars ty)

  isCopyableDataType : Term -> Bool
  isCopyableDataType = isCopyableDataTypeIn []

  isCopyableDataTypeArgs : List (Arg Term) -> Bool
  isCopyableDataTypeArgs args =
    not (typeContainsTypeArgsIn [] args)

  isSmallIndexArgument : List Nat -> Term -> Bool
  isSmallIndexArgument valueParams (var index []) =
    smallNatMember index valueParams
  isSmallIndexArgument _ _ = False

  isUniverseLevelTerm : Term -> Bool
  isUniverseLevelTerm (def nm _) =
    nameMember nm (trustedUniverses learnerBendManifest)
  isUniverseLevelTerm _ = False

  copyableTelDomainsAcc :
    List Nat ->
    Refl.Telescope -> List Bool
  copyableTelDomainsAcc _ [] = []
  copyableTelDomainsAcc largeVars (record { fst = _ ; snd = arg _ dom } ∷ tel) =
    let small = isCopyableDataTypeIn largeVars dom
        large′ =
          if small then smallShiftIndices largeVars
          else zero ∷ smallShiftIndices largeVars
    in small ∷ copyableTelDomainsAcc large′ tel

  copyableTelDomains :
    Refl.Telescope -> List Bool
  copyableTelDomains tel = smallReverse (copyableTelDomainsAcc [] tel)

  auditNatEq : Nat -> Nat -> Bool
  auditNatEq zero    zero    = True
  auditNatEq zero    (suc _) = False
  auditNatEq (suc _) zero    = False
  auditNatEq (suc a) (suc b) = auditNatEq a b

  natLe : Nat -> Nat -> Bool
  natLe zero    _       = True
  natLe (suc _) zero    = False
  natLe (suc a) (suc b) = natLe a b

  natAdd : Nat -> Nat -> Nat
  natAdd zero    b = b
  natAdd (suc a) b = suc (natAdd a b)

  natMax : Nat -> Nat -> Nat
  natMax zero    b       = b
  natMax (suc a) zero    = suc a
  natMax (suc a) (suc b) = suc (natMax a b)

  natMem : Nat -> List Nat -> Bool
  natMem _ []       = False
  natMem x (y ∷ ys) = auditNatEq x y || natMem x ys

  shiftIdxs : List Nat -> List Nat
  shiftIdxs []       = []
  shiftIdxs (x ∷ xs) = suc x ∷ shiftIdxs xs

  shiftNIdxs : Nat -> List Nat -> List Nat
  shiftNIdxs zero    xs = xs
  shiftNIdxs (suc n) xs = shiftNIdxs n (shiftIdxs xs)

  listLen : ∀ {A : Set} -> List A -> Nat
  listLen []       = zero
  listLen (_ ∷ xs) = suc (listLen xs)

  incAt : Nat -> List Nat -> List Nat
  incAt zero    []       = suc zero ∷ []
  incAt zero    (c ∷ cs) = suc c ∷ cs
  incAt (suc n) []       = zero ∷ incAt n []
  incAt (suc n) (c ∷ cs) = c ∷ incAt n cs

  vecAdd : List Nat -> List Nat -> List Nat
  vecAdd []       ys       = ys
  vecAdd (x ∷ xs) []       = x ∷ xs
  vecAdd (x ∷ xs) (y ∷ ys) = natAdd x y ∷ vecAdd xs ys

  vecMax : List Nat -> List Nat -> List Nat
  vecMax []       ys       = ys
  vecMax (x ∷ xs) []       = x ∷ xs
  vecMax (x ∷ xs) (y ∷ ys) = natMax x y ∷ vecMax xs ys

  allZeroCounts : List Nat -> Bool
  allZeroCounts []       = True
  allZeroCounts (c ∷ cs) = auditNatEq c zero && allZeroCounts cs

  revAcc : ∀ {A : Set} -> List A -> List A -> List A
  revAcc acc []       = acc
  revAcc acc (x ∷ xs) = revAcc (x ∷ acc) xs

  reverseList : ∀ {A : Set} -> List A -> List A
  reverseList xs = revAcc [] xs

  collectErasedIdxs : Nat -> Refl.Telescope -> List Nat
  collectErasedIdxs _ [] = []
  collectErasedIdxs idx (record { fst = _ ; snd = dom } ∷ ts) =
    if isErasedDomain dom
      then idx ∷ collectErasedIdxs (suc idx) ts
      else collectErasedIdxs (suc idx) ts

  -- Type and universe binders are not runtime data, even when quantity ω.
  collectTypeIdxs : Nat -> Refl.Telescope -> List Nat
  collectTypeIdxs _ [] = []
  collectTypeIdxs idx (record { fst = _ ; snd = arg _ dom } ∷ ts) =
    if isSortOrLevel dom
      then idx ∷ collectTypeIdxs (suc idx) ts
      else collectTypeIdxs (suc idx) ts

  popLam0 : (List Nat × Bool) -> (List Nat × Bool)
  popLam0 ([]      , ok) = ([] , ok)
  popLam0 (c0 ∷ cs , ok) = (cs , ok && natLe c0 (suc zero))

  peelTel :
    Refl.Telescope ->
    List Bool -> List Nat -> (List Occur × (Bool × List Nat))
  peelTel [] [] bcs = ([] , (True , bcs))
  peelTel [] (_ ∷ _) bcs = ([] , (False , bcs))
  peelTel (_ ∷ tel) [] _ = ([] , (False , []))
  peelTel (_ ∷ tel) (_ ∷ flags) [] with peelTel tel flags []
  ... | (occs , (ok , remCs)) = (□ ∷ occs , (ok , remCs))
  peelTel (record { fst = _ ; snd = arg info dom } ∷ tel) (copyable ∷ flags) (c ∷ cs)
    with peelTel tel flags cs
  ... | (occs , (okRest , remCs)) with isErasedDomain (arg info dom)
  ...   | True  = (□ ∷ occs , (okRest && auditNatEq c zero , remCs))
  ...   | False with copyable
  ...     | True  = (□ ∷ occs , (okRest , remCs))
  ...     | False =
        ((if auditNatEq c (suc zero) then ■ else □) ∷ occs ,
         (okRest && natLe c (suc zero) , remCs))

  isPrimitiveCopyBoundary : Name -> Bool
  isPrimitiveCopyBoundary fn = copyBoundaryMember fn (copyPolicy learnerBendManifest)

  isRawDup : Name -> Bool
  isRawDup nm = rawCopyMember nm (copyPolicy learnerBendManifest)

  trustedAxiom : Name -> Bool
  trustedAxiom nm = nameMember nm (trustedAxioms learnerBendManifest)

  trustedPrimitive : Name -> Bool
  trustedPrimitive nm = nameMember nm (trustedPrimitives learnerBendManifest)

  isUniverseTypeName : Name -> Bool
  isUniverseTypeName nm = primQNameEquality nm (quote Level)

  trustedInstance : Name -> Bool
  trustedInstance nm = nameMember nm (trustedInstances learnerBendManifest)

  trustedUniverse : Name -> Bool
  trustedUniverse nm = nameMember nm (trustedUniverses learnerBendManifest)

  {-
    Universe constructors occur in reflected type applications, not as
    live runtime values. Their heads are restricted by trustedUniverses.
  -}
  @0 lzeroIsUniverseLevel :
    isUniverseLevelTerm (def (quote Agda.Primitive.lzero) []) ≡ True
  lzeroIsUniverseLevel = refl

  isAgda2HsErasedConstraint : Name -> Bool
  isAgda2HsErasedConstraint nm = nameMember nm (erasedConstraints learnerBendManifest)

  isAllowedRewriteRule : Name -> Bool
  isAllowedRewriteRule nm = nameMember nm (rewriteRules learnerBendManifest)


  isLeafAllowed : List Name -> Name -> Name -> Bool
  isLeafAllowed adapters _ fn =
    trustedAxiom fn ||
    trustedPrimitive fn ||
    trustedInstance fn ||
    trustedUniverse fn ||
    isUniverseTypeName fn ||
    (isRawDup fn && nameMember fn adapters)

  @0 levelUniverseIsAnAuditLeaf :
    isLeafAllowed [] (quote Level) (quote Level) ≡ True
  levelUniverseIsAnAuditLeaf = refl

  @0 existingEqClassIsAnAuditLeaf :
    isLeafAllowed [] (quote Eq) (quote Eq) ≡ True
  existingEqClassIsAnAuditLeaf = refl

  @0 existingOrdClassIsAnAuditLeaf :
    isLeafAllowed [] (quote Ord) (quote Ord) ≡ True
  existingOrdClassIsAnAuditLeaf = refl

  mutual
    auditPattern : List Name -> Refl.Pattern -> Bool
    auditPattern wl (Refl.con _ ps) =
      auditPatterns wl ps
    auditPattern _ (Refl.var _)    = True
    auditPattern _ (Refl.lit _)    = True
    auditPattern _ (Refl.dot _)    = False
    auditPattern _ (Refl.proj _)   = False
    auditPattern _ (Refl.absurd _) = False

    -- Erased arguments include inaccessible indices of indexed runtime
    -- containers (for example NatRangeStream's finite length). They carry
    -- no runtime occurrence, so only runtime argument patterns are audited.
    auditPatterns : List Name -> List (Arg Refl.Pattern) -> Bool
    auditPatterns _ [] = True
    auditPatterns wl (arg info p ∷ ps) with isRuntimeArg info
    ... | False = auditPatterns wl ps
    ... | True = auditPattern wl p && auditPatterns wl ps

    isTypeLevelArg : List Nat -> List Nat -> Term -> Bool
    isTypeLevelArg erasedIdxs typeIdxs (var k []) =
      natMem k erasedIdxs || natMem k typeIdxs
    isTypeLevelArg _ _ (agda-sort _) = True
    isTypeLevelArg erasedIdxs typeIdxs (Refl.pi (arg info d) (Refl.abs _ c)) =
      isTypeLevelArg erasedIdxs typeIdxs d &&
      isTypeLevelArg
        (if isErasedDomain (arg info d) then zero ∷ shiftIdxs erasedIdxs else shiftIdxs erasedIdxs)
        (if isSortOrLevel d then zero ∷ shiftIdxs typeIdxs else shiftIdxs typeIdxs)
        c
    isTypeLevelArg erasedIdxs typeIdxs (def _ es) =
      allTypeLevelArgs erasedIdxs typeIdxs es
    isTypeLevelArg _ _ _ = False

    allTypeLevelArgs : List Nat -> List Nat -> List (Arg Term) -> Bool
    allTypeLevelArgs _ _ [] = True
    allTypeLevelArgs erasedIdxs typeIdxs (arg _ t ∷ es) =
      isTypeLevelArg erasedIdxs typeIdxs t &&
      allTypeLevelArgs erasedIdxs typeIdxs es

    auditTermVec : List Name -> List Nat -> List Nat -> Bool -> Term -> (List Nat × Bool)
    auditTermVec wl erasedIdxs typeIdxs _ (var x es) =
      let (ec , ok) = auditElimsVec wl erasedIdxs typeIdxs False es
      in ((if natMem x erasedIdxs then ec else incAt x ec) , ok)
    auditTermVec wl erasedIdxs typeIdxs _ (con _ es) =
      auditElimsVec wl erasedIdxs typeIdxs False es
    auditTermVec wl erasedIdxs typeIdxs allowDup (def f es) =
      if isPrimitiveCopyBoundary f
        then auditCopyPairSpine wl erasedIdxs typeIdxs es
        else if isRawDup f then ([] , False)
        else auditElimsVec wl erasedIdxs typeIdxs False es
    auditTermVec wl erasedIdxs typeIdxs _ (lam _ (Refl.abs _ body)) =
      popLam0 (auditTermVec wl (shiftIdxs erasedIdxs) (shiftIdxs typeIdxs) False body)
    auditTermVec _ _ _ _ (pat-lam [] _) = ([] , False)
    auditTermVec wl erasedIdxs typeIdxs _ (pat-lam (c ∷ cs) es) =
      let (ec , eok) = auditElimsVec wl erasedIdxs typeIdxs False es
          (cc , cok) = auditClausesVec wl erasedIdxs typeIdxs False (c ∷ cs)
      in (vecAdd ec cc , eok && cok)
    auditTermVec _ _ _ _ (lit _)       = ([] , True)
    auditTermVec _ _ _ _ (meta _ _)    = ([] , False)
    auditTermVec _ _ _ _ unknown       = ([] , False)
    auditTermVec _ _ _ _ (Refl.pi _ _)  = ([] , False)
    auditTermVec _ _ _ _ (agda-sort _) = ([] , False)

    auditCopyPairSpine : List Name -> List Nat -> List Nat -> List (Arg Term) -> (List Nat × Bool)
    auditCopyPairSpine _ _ _ [] = ([] , False)
    auditCopyPairSpine wl erasedIdxs typeIdxs (arg info term ∷ es) with isRuntimeArg info
    ... | False = auditCopyPairSpine wl erasedIdxs typeIdxs es
    ... | True with isVisibleArg info
    ...   | False =
      if isTypeLevelArg erasedIdxs typeIdxs term
        then auditCopyPairSpine wl erasedIdxs typeIdxs es
        else ([] , False)
    ...   | True =
      let (c1 , ok1) = auditCopyArgument wl erasedIdxs typeIdxs term
          (c2 , ok2) = auditElimsVec wl erasedIdxs typeIdxs False es
      in (vecAdd c1 c2 , ok1 && ok2)

    auditCopyArgument : List Name -> List Nat -> List Nat -> Term -> (List Nat × Bool)
    auditCopyArgument wl erasedIdxs typeIdxs (def f es) =
      let (ec , ok) = auditElimsVec wl erasedIdxs typeIdxs False es
      in (ec , ok && nameMember f wl && isRawDup f)
    auditCopyArgument _ _ _ _ = ([] , False)

    auditElimsVec : List Name -> List Nat -> List Nat -> Bool -> List (Arg Term) -> (List Nat × Bool)
    auditElimsVec _ _ _ _ [] = ([] , True)
    auditElimsVec wl erasedIdxs typeIdxs allowDup (arg info t ∷ es) with isRuntimeArg info
    ... | False = auditElimsVec wl erasedIdxs typeIdxs allowDup es
    ... | True  =
      if (not (isVisibleArg info)) && isTypeLevelArg erasedIdxs typeIdxs t
        then auditElimsVec wl erasedIdxs typeIdxs allowDup es
        else (let (c1 , ok1) = auditTermVec wl erasedIdxs typeIdxs allowDup t
                  (c2 , ok2) = auditElimsVec wl erasedIdxs typeIdxs allowDup es
              in (vecAdd c1 c2 , ok1 && ok2))

    auditClausesVec : List Name -> List Nat -> List Nat -> Bool -> List Clause -> (List Nat × Bool)
    auditClausesVec _ _ _ _ [] = ([] , True)
    auditClausesVec _ _ _ _ (absurd-clause _ _ ∷ _) = ([] , False)
    auditClausesVec wl outerErased outerTypeIdxs allowDup (clause tel ps body ∷ cs) =
      let pok                    = auditPatterns wl ps
          revTel                 = reverseList tel
          innerErased            = appendNats (collectErasedIdxs zero revTel) (shiftNIdxs (listLen tel) outerErased)
          innerTypeIdxs          = appendNats (collectTypeIdxs zero revTel) (shiftNIdxs (listLen tel) outerTypeIdxs)
          (bcs , bok)            = auditTermVec wl innerErased innerTypeIdxs allowDup body
          copyFlags              = copyableTelDomains tel
          (_ , (inOk , outerCs)) = peelTel revTel copyFlags bcs
          (ccs , cok)            = auditClausesVec wl outerErased outerTypeIdxs allowDup cs
      in (vecMax outerCs ccs , pok && bok && inOk && cok)

  mutual
    -- Structural audit without the lambda binder-count check. Used only to
    -- distinguish nested affine-use failures from malformed reflected terms.
    auditTermShape : List Name -> List Nat -> List Nat -> Term -> Bool
    auditTermShape wl erasedIdxs typeIdxs (var _ es) =
      auditElimsShape wl erasedIdxs typeIdxs es
    auditTermShape wl erasedIdxs typeIdxs (con _ es) =
      auditElimsShape wl erasedIdxs typeIdxs es
    auditTermShape wl erasedIdxs typeIdxs (def f es) =
      if isPrimitiveCopyBoundary f
        then auditCopyPairShape wl erasedIdxs typeIdxs es
        else if isRawDup f then False
        else auditElimsShape wl erasedIdxs typeIdxs es
    auditTermShape wl erasedIdxs typeIdxs (lam _ (Refl.abs _ body)) =
      auditTermShape wl (shiftIdxs erasedIdxs) (shiftIdxs typeIdxs) body
    auditTermShape _ _ _ (pat-lam [] _) = False
    auditTermShape wl erasedIdxs typeIdxs (pat-lam (c ∷ cs) es) =
      auditElimsShape wl erasedIdxs typeIdxs es &&
      auditClausesShape wl erasedIdxs typeIdxs (c ∷ cs)
    auditTermShape _ _ _ (lit _) = True
    auditTermShape _ _ _ (meta _ _) = False
    auditTermShape _ _ _ unknown = False
    auditTermShape _ _ _ (Refl.pi _ _) = False
    auditTermShape _ _ _ (agda-sort _) = False

    auditElimsShape : List Name -> List Nat -> List Nat -> List (Arg Term) -> Bool
    auditElimsShape _ _ _ [] = True
    auditElimsShape wl erasedIdxs typeIdxs (arg info term ∷ es) with isRuntimeArg info
    ... | False = auditElimsShape wl erasedIdxs typeIdxs es
    ... | True =
      if (not (isVisibleArg info)) && isTypeLevelArg erasedIdxs typeIdxs term
        then auditElimsShape wl erasedIdxs typeIdxs es
        else auditTermShape wl erasedIdxs typeIdxs term &&
             auditElimsShape wl erasedIdxs typeIdxs es

    {-
      Structural copy-boundary check. Unlike auditCopyPairSpine, this does not
      run affine binder counts inside the continuation; auditTermVec owns that.
    -}
    auditCopyPairShape : List Name -> List Nat -> List Nat -> List (Arg Term) -> Bool
    auditCopyPairShape _ _ _ [] = False
    auditCopyPairShape wl erasedIdxs typeIdxs (arg info term ∷ es) with isRuntimeArg info
    ... | False = auditCopyPairShape wl erasedIdxs typeIdxs es
    ... | True with isVisibleArg info
    ...   | False =
      isTypeLevelArg erasedIdxs typeIdxs term &&
      auditCopyPairShape wl erasedIdxs typeIdxs es
    ...   | True =
      auditCopyArgumentShape wl erasedIdxs typeIdxs term &&
      auditElimsShape wl erasedIdxs typeIdxs es

    auditCopyArgumentShape : List Name -> List Nat -> List Nat -> Term -> Bool
    auditCopyArgumentShape wl erasedIdxs typeIdxs (def adapter args) =
      nameMember adapter wl && isRawDup adapter &&
      auditElimsShape wl erasedIdxs typeIdxs args
    auditCopyArgumentShape _ _ _ _ = False

    auditClausesShape : List Name -> List Nat -> List Nat -> List Clause -> Bool
    auditClausesShape _ _ _ [] = True
    auditClausesShape _ _ _ (absurd-clause _ _ ∷ _) = False
    auditClausesShape wl outerErased outerTypeIdxs (clause tel ps body ∷ cs) =
      auditPatterns wl ps &&
      let revTel = reverseList tel
          innerErased =
            appendNats (collectErasedIdxs zero revTel)
              (shiftNIdxs (listLen tel) outerErased)
          innerTypeIdxs =
            appendNats (collectTypeIdxs zero revTel)
              (shiftNIdxs (listLen tel) outerTypeIdxs)
      in auditTermShape wl innerErased innerTypeIdxs body &&
         auditClausesShape wl outerErased outerTypeIdxs cs

    {-
      Return the first rejected global head when the structural walk fails.
      This is diagnostic only: acceptance remains governed by auditTermShape.
    -}
    auditTermShapeBadHeads : List Name -> List Nat -> List Nat -> Term -> List Name
    auditTermShapeBadHeads wl erasedIdxs typeIdxs (var _ es) =
      auditTermShapeBadElims wl erasedIdxs typeIdxs es
    auditTermShapeBadHeads wl erasedIdxs typeIdxs (con _ es) =
      auditTermShapeBadElims wl erasedIdxs typeIdxs es
    auditTermShapeBadHeads wl erasedIdxs typeIdxs (def f es) =
      if isPrimitiveCopyBoundary f
        then auditCopyShapeBadHeads wl erasedIdxs typeIdxs f es
        else if isRawDup f
          then f ∷ auditTermShapeBadElims wl erasedIdxs typeIdxs es
          else auditTermShapeBadElims wl erasedIdxs typeIdxs es
    auditTermShapeBadHeads wl erasedIdxs typeIdxs (lam _ (Refl.abs _ body)) =
      auditTermShapeBadHeads wl (shiftIdxs erasedIdxs) (shiftIdxs typeIdxs) body
    auditTermShapeBadHeads _ _ _ (pat-lam [] _) = []
    auditTermShapeBadHeads wl erasedIdxs typeIdxs (pat-lam (c ∷ cs) es) =
      appendNames (auditTermShapeBadElims wl erasedIdxs typeIdxs es)
        (auditTermShapeBadClauses wl erasedIdxs typeIdxs (c ∷ cs))
    auditTermShapeBadHeads _ _ _ (lit _) = []
    auditTermShapeBadHeads _ _ _ (meta _ _) = []
    auditTermShapeBadHeads _ _ _ unknown = []
    auditTermShapeBadHeads _ _ _ (Refl.pi _ _) = []
    auditTermShapeBadHeads _ _ _ (agda-sort _) = []
    auditCopyShapeBadHeads :
      List Name -> List Nat -> List Nat -> Name -> List (Arg Term) -> List Name
    auditCopyShapeBadHeads wl erasedIdxs typeIdxs f es =
      let (_ , ok) = auditCopyPairSpine wl erasedIdxs typeIdxs es
          badTail = auditCopySpineBadHeads wl erasedIdxs typeIdxs f es
      in if ok
           then badTail
           else firstBadOrSelf f badTail

    auditCopySpineBadHeads :
      List Name -> List Nat -> List Nat -> Name -> List (Arg Term) -> List Name
    auditCopySpineBadHeads _ _ _ f [] = f ∷ []
    auditCopySpineBadHeads wl erasedIdxs typeIdxs f (arg info term ∷ es)
      with isRuntimeArg info
    ... | False = auditCopySpineBadHeads wl erasedIdxs typeIdxs f es
    ... | True with isVisibleArg info
    ...   | False =
      if isTypeLevelArg erasedIdxs typeIdxs term
        then auditCopySpineBadHeads wl erasedIdxs typeIdxs f es
        else f ∷ []
    ...   | True =
      appendNames (auditCopyAdapterBadHeads wl erasedIdxs typeIdxs term)
        (auditTermShapeBadElims wl erasedIdxs typeIdxs es)

    auditCopyAdapterBadHeads : List Name -> List Nat -> List Nat -> Term -> List Name
    auditCopyAdapterBadHeads wl erasedIdxs typeIdxs (def adapter args) =
      let (_ , ok) = auditElimsVec wl erasedIdxs typeIdxs False args
      in if ok && nameMember adapter wl && isRawDup adapter
           then []
           else adapter ∷ []
    auditCopyAdapterBadHeads _ _ _ _ = []

    firstBadOrSelf : Name -> List Name -> List Name
    firstBadOrSelf f [] = f ∷ []
    firstBadOrSelf _ bad = bad

    auditTermShapeBadElims : List Name -> List Nat -> List Nat -> List (Arg Term) -> List Name
    auditTermShapeBadElims _ _ _ [] = []
    auditTermShapeBadElims wl erasedIdxs typeIdxs (arg info term ∷ es) =
      if isRuntimeArg info
        then appendNames (auditTermShapeBadHeads wl erasedIdxs typeIdxs term)
             (auditTermShapeBadElims wl erasedIdxs typeIdxs es)
        else auditTermShapeBadElims wl erasedIdxs typeIdxs es

    auditTermShapeBadClauses : List Name -> List Nat -> List Nat -> List Clause -> List Name
    auditTermShapeBadClauses _ _ _ [] = []
    auditTermShapeBadClauses _ _ _ (absurd-clause _ _ ∷ _) = []
    auditTermShapeBadClauses wl outerErased outerTypeIdxs (clause tel _ body ∷ cs) =
      let revTel = reverseList tel
          innerErased =
            appendNats (collectErasedIdxs zero revTel)
              (shiftNIdxs (listLen tel) outerErased)
          innerTypeIdxs =
            appendNats (collectTypeIdxs zero revTel)
              (shiftNIdxs (listLen tel) outerTypeIdxs)
      in appendNames (auditTermShapeBadHeads wl innerErased innerTypeIdxs body)
         (auditTermShapeBadClauses wl outerErased outerTypeIdxs cs)

    -- Pattern-only traversal, so an inner pat-lam rejection is reported
    -- separately from ordinary body/reference failure.
    patternAuditTerm : List Name -> Term -> Bool
    patternAuditTerm wl (var _ es) = patternAuditElims wl es
    patternAuditTerm wl (con _ es) = patternAuditElims wl es
    patternAuditTerm wl (def _ es) = patternAuditElims wl es
    patternAuditTerm wl (lam _ (Refl.abs _ body)) =
      patternAuditTerm wl body
    patternAuditTerm _ (pat-lam [] _) = False
    patternAuditTerm wl (pat-lam (c ∷ cs) es) =
      patternAuditElims wl es && patternAuditClauses wl (c ∷ cs)
    patternAuditTerm _ (lit _) = True
    patternAuditTerm _ (meta _ _) = True
    patternAuditTerm _ unknown = True
    patternAuditTerm _ (Refl.pi _ _) = True
    patternAuditTerm _ (agda-sort _) = True

    patternAuditElims : List Name -> List (Arg Term) -> Bool
    patternAuditElims _ [] = True
    patternAuditElims wl (arg info term ∷ es) with isRuntimeArg info
    ... | False = patternAuditElims wl es
    ... | True = patternAuditTerm wl term && patternAuditElims wl es

    patternAuditClauses : List Name -> List Clause -> Bool
    patternAuditClauses _ [] = True
    patternAuditClauses _ (absurd-clause _ _ ∷ _) = False
    patternAuditClauses wl (clause _ ps body ∷ cs) =
      auditPatterns wl ps &&
      patternAuditTerm wl body &&
      patternAuditClauses wl cs


  mergeOcc : Occur -> Occur -> Occur
  mergeOcc □ □ = □
  mergeOcc _ _ = ■

  lubOccsFlex : List Occur -> List Occur -> List Occur
  lubOccsFlex []       ys       = ys
  lubOccsFlex xs       []       = xs
  lubOccsFlex (x ∷ xs) (y ∷ ys) = mergeOcc x y ∷ lubOccsFlex xs ys

  auditClauseBody : List Name -> Bool -> Refl.Telescope -> List (Arg Refl.Pattern) -> Term -> (List Occur × Bool)
  auditClauseBody wl allowDup tel ps body =
    let pok                    = auditPatterns wl ps
        revTel                 = reverseList tel
        erasedIdxs             = collectErasedIdxs zero revTel
        typeIdxs               = collectTypeIdxs zero revTel
        (bcs , bok)            = auditTermVec wl erasedIdxs typeIdxs allowDup body
        copyFlags              = copyableTelDomains tel
        (occs , (inOk , remCs)) = peelTel revTel copyFlags bcs
    in (reverseList occs , pok && bok && inOk && allZeroCounts remCs)

  auditTopClausesAcc : List Name -> Bool -> List Occur -> List Clause -> (List Occur × Bool)
  auditTopClausesAcc _ _ acc [] = (acc , True)
  auditTopClausesAcc _ _ _ (absurd-clause _ _ ∷ _) = ([] , False)
  auditTopClausesAcc wl allowDup acc (clause tel ps body ∷ cs) =
    let (o1 , ok1)  = auditClauseBody wl allowDup tel ps body
        (res , okR) = auditTopClausesAcc wl allowDup (lubOccsFlex acc o1) cs
    in (res , ok1 && okR)

  auditTopClauses : List Name -> Bool -> List Clause -> (List Occur × Bool)
  auditTopClauses _ _ [] = ([] , False)
  auditTopClauses _ _ (absurd-clause _ _ ∷ _) = ([] , False)
  auditTopClauses wl allowDup (clause tel ps body ∷ cs) =
    let (o1 , ok1)  = auditClauseBody wl allowDup tel ps body
        (res , okR) = auditTopClausesAcc wl allowDup o1 cs
    in (res , ok1 && okR)

  mutual
    refsTermAcc : Term -> List Name -> List Name
    refsTermAcc (var _ es) rest = refsElimsAcc es rest
    refsTermAcc (con c es) rest = c ∷ refsElimsAcc es rest
    refsTermAcc (def f es) rest = f ∷ refsElimsAcc es rest
    refsTermAcc (lam _ (Refl.abs _ body)) rest = refsTermAcc body rest
    refsTermAcc (pat-lam cs es) rest =
      refsElimsAcc es (refsClausesAcc cs rest)
    refsTermAcc (meta _ es) rest = refsElimsAcc es rest
    refsTermAcc _ rest = rest

    refsElimsAcc : List (Arg Term) -> List Name -> List Name
    refsElimsAcc [] rest = rest
    refsElimsAcc (arg info term ∷ es) rest =
      if isRuntimeArg info
        then refsTermAcc term (refsElimsAcc es rest)
        else refsElimsAcc es rest

    refsPatAcc : Refl.Pattern -> List Name -> List Name
    refsPatAcc (Refl.con c ps) rest = c ∷ refsPatsAcc ps rest
    refsPatAcc (Refl.dot t) rest = refsTermAcc t rest
    refsPatAcc (Refl.proj f) rest = f ∷ rest
    refsPatAcc _ rest = rest

    refsPatsAcc : List (Arg Refl.Pattern) -> List Name -> List Name
    refsPatsAcc [] rest = rest
    refsPatsAcc (arg _ p ∷ ps) rest = refsPatAcc p (refsPatsAcc ps rest)

    refsClausesAcc : List Clause -> List Name -> List Name
    refsClausesAcc [] rest = rest
    refsClausesAcc (absurd-clause _ ps ∷ cs) rest =
      refsPatsAcc ps (refsClausesAcc cs rest)
    refsClausesAcc (clause _ ps body ∷ cs) rest =
      refsPatsAcc ps (refsTermAcc body (refsClausesAcc cs rest))

  refsClauses : List Clause -> List Name
  refsClauses clauses = refsClausesAcc clauses []

  @0 intCopyAdapterAccepted :
    auditCopyArgument (quote dupInt ∷ []) [] [] (def (quote dupInt) []) ≡ ([] , True)
  intCopyAdapterAccepted = refl

  @0 integerCopyAdapterAccepted :
    auditCopyArgument (quote dupInteger ∷ []) [] [] (def (quote dupInteger) []) ≡ ([] , True)
  integerCopyAdapterAccepted = refl

  @0 natCopyAdapterAccepted :
    auditCopyArgument (quote dupNat ∷ []) [] [] (def (quote dupNat) []) ≡ ([] , True)
  natCopyAdapterAccepted = refl

  @0 boolCopyAdapterAccepted :
    auditCopyArgument (quote dupBool ∷ []) [] [] (def (quote dupBool) []) ≡ ([] , True)
  boolCopyAdapterAccepted = refl

  @0 unapprovedCopyAdapterRejected :
    auditCopyArgument (quote dupNat ∷ []) [] [] (def (quote dupInt) []) ≡ ([] , False)
  unapprovedCopyAdapterRejected = refl

  @0 rawCopyOutsideSplit2Rejected :
    auditTermVec (quote dupInt ∷ []) [] [] False (def (quote dupInt) []) ≡ ([] , False)
  rawCopyOutsideSplit2Rejected = refl

  @0 erasedVariableUseConsumesNoRuntimeQuantity :
    auditTermVec (quote dupInt ∷ []) (zero ∷ []) [] False (var zero []) ≡ ([] , True)
  erasedVariableUseConsumesNoRuntimeQuantity = refl

  @0 hiddenSetParameterIsATypeIndex :
    collectTypeIdxs zero
      (record { fst = Refl.primShowQName (quote Nat) ; snd =
        arg (arg-info hidden (modality relevant quantity-ω))
          (agda-sort (Refl.set (def (quote lzero) []))) } ∷ [])
      ≡ zero ∷ []
  hiddenSetParameterIsATypeIndex = refl

  @0 hiddenTypeArgumentConsumesNoRuntimeQuantity :
    auditElimsVec [] [] (zero ∷ []) False
      (arg (arg-info hidden (modality relevant quantity-ω))
        (var zero []) ∷ [])
      ≡ ([] , True)
  hiddenTypeArgumentConsumesNoRuntimeQuantity = refl

  @0 visibleUseOfTypeParameterRemainsComputational :
    auditTermVec [] [] (zero ∷ []) False (var zero [])
      ≡ (suc zero ∷ [] , True)
  visibleUseOfTypeParameterRemainsComputational = refl



  mutual
    noOccIn : Name -> Term -> Bool
    noOccIn d (var _ es) = noOccInArgs d es
    noOccIn d (con c es) = not (primQNameEquality d c) && noOccInArgs d es
    noOccIn d (def f es) = not (primQNameEquality d f) && noOccInArgs d es
    noOccIn d (lam _ (Refl.abs _ b)) = noOccIn d b
    noOccIn d (Refl.pi (arg _ a) (Refl.abs _ b)) = noOccIn d a && noOccIn d b
    noOccIn _ (lit _) = True
    noOccIn _ (agda-sort _) = True
    noOccIn _ _ = False

    noOccInArgs : Name -> List (Arg Term) -> Bool
    noOccInArgs _ [] = True
    noOccInArgs d (arg info t ∷ es) =
      if isRuntimeArg info then noOccIn d t && noOccInArgs d es else noOccInArgs d es

    posField : Name -> Term -> Bool
    posField d (Refl.pi (arg info dom) (Refl.abs _ cod)) =
      if isErasedDomain (arg info dom)
        then posField d cod
        else noOccIn d dom && posField d cod
    posField _ t = auditValType t

    auditStrictlyPositive : Name -> Refl.Type -> Bool
    auditStrictlyPositive d (Refl.pi (arg info dom) (Refl.abs _ cod)) =
      if isErasedDomain (arg info dom)
        then auditStrictlyPositive d cod
        else posField d dom && auditStrictlyPositive d cod
    auditStrictlyPositive _ t = auditValType t

    auditValType : Term -> Bool
    auditValType (var _ es) = auditValTypeArgs es
    auditValType (def _ es) = auditValTypeArgs es
    auditValType (con _ es) = auditValTypeArgs es
    -- Thunk is indexed by a size-indexed type family; inspect its body rather
    -- than rejecting the lambda as an opaque runtime value.
    auditValType (lam _ (Refl.abs _ body)) = auditValType body
    auditValType (lit _)    = True
    auditValType (agda-sort _) = True
    auditValType (Refl.pi (arg info d) (Refl.abs _ c)) with isErasedDomain (arg info d)
    ... | True  = auditValType c
    ... | False = auditValType d && auditValType c
    auditValType _ = False

    auditValTypeArgs : List (Arg Term) -> Bool
    auditValTypeArgs [] = True
    auditValTypeArgs (arg info t ∷ es) =
      if isRuntimeArg info && not (isUniverseLevelTerm t)
        then auditValType t && auditValTypeArgs es
        else auditValTypeArgs es

    isLevelTypeDomain : Term -> Bool
    isLevelTypeDomain (def nm []) = primQNameEquality nm (quote Level)
    isLevelTypeDomain _ = False

    isDataTypeParameterDomain : Term -> Bool
    isDataTypeParameterDomain = isSortOrLevel

    isCopyableDataFieldType :
      Name -> List Nat -> List Nat -> List Nat -> Term -> Bool
    isCopyableDataFieldType _ _ _ _ ty =
      not (typeContainsTypeIn [] ty)

    {-
      Each runtime field is checked by the same hereditary Type-occurrence scan.
      Generic parameters are conditional in the datatype declaration; each
      instantiated use is checked again in its actual binder context.
    -}
    auditCopyableDataFields :
      Name -> Nat -> List Nat -> List Nat -> Refl.Type -> Bool
    auditCopyableDataFields owner (suc parameters) typeParams levelParams
      (Refl.pi (arg _ dom) (Refl.abs _ cod)) =
        if isLevelTypeDomain dom
          then auditCopyableDataFields owner (suc parameters)
            (shiftIdxs typeParams) (zero ∷ shiftIdxs levelParams) cod
        else if isDataTypeParameterDomain dom
          then auditCopyableDataFields owner parameters
            (zero ∷ shiftIdxs typeParams) (shiftIdxs levelParams) cod
        else auditCopyableDataFields owner parameters
          (shiftIdxs typeParams) (shiftIdxs levelParams) cod
    auditCopyableDataFields owner zero typeParams levelParams
      (Refl.pi (arg info dom) (Refl.abs _ cod)) =
        if isRuntimeArg info
          then isCopyableDataFieldType owner typeParams levelParams [] dom &&
               auditCopyableDataFields owner zero
                 (shiftIdxs typeParams) (shiftIdxs levelParams) cod
          else auditCopyableDataFields owner zero
            (shiftIdxs typeParams) (shiftIdxs levelParams) cod
    auditCopyableDataFields _ _ _ _ _ = True

    refsValTypeAcc : Term -> List Name -> List Name
    refsValTypeAcc (var _ es) rest = refsTypeArgsAcc es rest
    refsValTypeAcc (def d es) rest = d ∷ refsTypeArgsAcc es rest
    refsValTypeAcc (con c es) rest = c ∷ refsTypeArgsAcc es rest
    refsValTypeAcc (Refl.pi (arg info d) (Refl.abs _ c)) rest
      with isErasedDomain (arg info d)
    ... | True  = refsValTypeAcc c rest
    ... | False = refsValTypeAcc d (refsValTypeAcc c rest)
    refsValTypeAcc _ rest = rest

    refsTypeArgsAcc : List (Arg Term) -> List Name -> List Name
    refsTypeArgsAcc [] rest = rest
    refsTypeArgsAcc (arg info t ∷ es) rest =
      if isRuntimeArg info
        then refsValTypeAcc t (refsTypeArgsAcc es rest)
        else refsTypeArgsAcc es rest

    refsPolTypeAcc : Refl.Type -> List Name -> List Name
    refsPolTypeAcc (Refl.pi (arg info d) (Refl.abs _ c)) rest
      with isErasedDomain (arg info d)
    ... | True  = refsPolTypeAcc c rest
    ... | False = refsValTypeAcc d (refsPolTypeAcc c rest)
    refsPolTypeAcc (var _ es) rest = refsTypeArgsAcc es rest
    refsPolTypeAcc (def d es) rest = d ∷ refsTypeArgsAcc es rest
    refsPolTypeAcc (con c es) rest = c ∷ refsTypeArgsAcc es rest
    refsPolTypeAcc _ rest = rest

    refsPolType : Refl.Type -> List Name
    refsPolType ty = refsPolTypeAcc ty []

  @0 networkShapeIsReusableData :
    isCopyableDataType (def (quote NetworkShape) []) ≡ True
  networkShapeIsReusableData = refl

  @0 hyperIsReusableData :
    isCopyableDataType (def (quote Hyper) []) ≡ True
  hyperIsReusableData = refl

  @0 intIsReusableData :
    isCopyableDataType (def (quote Int) []) ≡ True
  intIsReusableData = refl

  @0 wordIsReusableData :
    isCopyableDataType (def (quote Word) []) ≡ True
  wordIsReusableData = refl
  @0 thunkWithErasedSizeIndexIsCopyable :
    isCopyableDataType
      (def (quote Haskell.Prim.Thunk.Thunk)
        (arg (arg-info hidden (modality relevant quantity-ω))
          (def (quote lzero) []) ∷
         arg (arg-info visible (modality relevant quantity-ω))
          (lam visible
            (Refl.abs (Refl.primShowQName (quote Nat))
              (def (quote NatRangeStream)
                (arg (arg-info visible (modality relevant quantity-0))
                  (var (suc zero) []) ∷ [])))) ∷
         arg (arg-info visible (modality relevant quantity-0))
          (def (quote ∞) []) ∷ [])) ≡ True
  thunkWithErasedSizeIndexIsCopyable = refl


  @0 emptyIsReusableData :
    isCopyableDataType (def (quote ⊥) []) ≡ True
  emptyIsReusableData = refl

  @0 listOfIntsIsReusableData :
    isCopyableDataType
      (def (quote List)
        (arg (arg-info hidden (modality relevant quantity-0))
          (def (quote Int) []) ∷ [])) ≡ True
  listOfIntsIsReusableData = refl

  @0 listOfParamStatesIsReusableData :
    isCopyableDataType
      (def (quote List)
        (arg (arg-info hidden (modality relevant quantity-0))
          (def (quote ParamState) []) ∷ [])) ≡ True
  listOfParamStatesIsReusableData = refl

  @0 listOfUnlistedConstraintIsNotReusable :
    isCopyableDataType
      (def (quote List)
        (arg (arg-info hidden (modality relevant quantity-0))
          (def (quote IsTrue) []) ∷ [])) ≡ False
  listOfUnlistedConstraintIsNotReusable = refl

  @0 listOfSmallFunctionsIsReusableData :
    isCopyableDataType
      (def (quote List)
        (arg (arg-info hidden (modality relevant quantity-0))
          (Refl.pi
            (arg (arg-info visible (modality relevant quantity-ω))
              (def (quote Int) []))
            (Refl.abs (Refl.primShowQName (quote Int)) (def (quote Bool) []))) ∷ [])) ≡ True
  listOfSmallFunctionsIsReusableData = refl

  @0 smallFunctionValuedFieldIsData :
    isCopyableDataFieldType (quote Int) [] [] []
      (Refl.pi
        (arg (arg-info visible (modality relevant quantity-ω))
          (def (quote Int) []))
        (Refl.abs (Refl.primShowQName (quote Int)) (def (quote Bool) []))) ≡ True
  smallFunctionValuedFieldIsData = refl

  @0 higherOrderSmallPiIsReusable :
    isCopyableDataType
      (Refl.pi
        (arg (arg-info visible (modality relevant quantity-ω))
          (def (quote Int) []))
        (Refl.abs (Refl.primShowQName (quote Int))
          (Refl.pi
            (arg (arg-info visible (modality relevant quantity-ω))
              (def (quote Bool) []))
            (Refl.abs (Refl.primShowQName (quote Int)) (def (quote Integer) []))))) ≡ True
  higherOrderSmallPiIsReusable = refl

  @0 IntFunctionToBoolIsSmall :
    isCopyableDataType
      (Refl.pi
        (arg (arg-info visible (modality relevant quantity-ω))
          (def (quote Int) []))
        (Refl.abs (Refl.primShowQName (quote Int)) (def (quote Bool) []))) ≡ True
  IntFunctionToBoolIsSmall = refl

  @0 BoolFunctionToTypeIsBig :
    isCopyableDataType
      (Refl.pi
        (arg (arg-info visible (modality relevant quantity-ω))
          (def (quote Bool) []))
        (Refl.abs (Refl.primShowQName (quote Int))
          (agda-sort (Refl.set (def (quote lzero) []))))) ≡ False
  BoolFunctionToTypeIsBig = refl

  @0 lambdaFamilyUsingUnknownBinderIsBig :
    isCopyableDataType
      (lam visible
        (Refl.abs (Refl.primShowQName (quote Int)) (var zero []))) ≡ False
  lambdaFamilyUsingUnknownBinderIsBig = refl

  @0 unusedUnknownLambdaDomainIsStillBig :
    isCopyableDataType
      (lam visible
        (Refl.abs (Refl.primShowQName (quote Int)) (def (quote Nat) []))) ≡ False
  unusedUnknownLambdaDomainIsStillBig = refl

  @0 UniverseDomainMakesDependentFunctionBig :
    isCopyableDataType
      (Refl.pi
        (arg (arg-info visible (modality relevant quantity-ω))
          (agda-sort (Refl.set (def (quote lzero) []))))
        (Refl.abs (Refl.primShowQName (quote Int))
          (Refl.pi
            (arg (arg-info visible (modality relevant quantity-ω))
              (var zero []))
            (Refl.abs (Refl.primShowQName (quote Int)) (def (quote Bool) []))))) ≡ False
  UniverseDomainMakesDependentFunctionBig = refl

  @0 relevantUniverseDomainIsNotErased :
    isErasedDomain
      (arg (arg-info visible (modality relevant quantity-ω))
        (agda-sort (Refl.set (def (quote lzero) [])))) ≡ False
  relevantUniverseDomainIsNotErased = refl

  @0 erasedUniverseDomainIsErased :
    isErasedDomain
      (arg (arg-info visible (modality relevant quantity-0))
        (agda-sort (Refl.set (def (quote lzero) [])))) ≡ True
  erasedUniverseDomainIsErased = refl

  @0 irrelevantUniverseDomainIsErased :
    isErasedDomain
      (arg (arg-info visible (modality Refl.irrelevant quantity-ω))
        (agda-sort (Refl.set (def (quote lzero) [])))) ≡ True
  irrelevantUniverseDomainIsErased = refl

  @0 universePiRemainsAffine :
    isCopyableDataType
      (Refl.pi
        (arg (arg-info visible (modality relevant quantity-ω))
          (agda-sort (Refl.set (def (quote lzero) []))))
        (Refl.abs (Refl.primShowQName (quote Int)) (def (quote Int) []))) ≡ False
  universePiRemainsAffine = refl

  @0 dependentSmallPiIndexIsReusable :
    isCopyableDataType
      (Refl.pi
        (arg (arg-info visible (modality relevant quantity-ω))
          (def (quote Nat) []))
        (Refl.abs (Refl.primShowQName (quote Int))
          (def (quote NatRangeStream)
            (arg (arg-info visible (modality relevant quantity-0))
              (var zero []) ∷ [])))) ≡ True
  dependentSmallPiIndexIsReusable = refl

  @0 successorDependentSmallPiIndexIsReusable :
    isCopyableDataType
      (Refl.pi
        (arg (arg-info visible (modality relevant quantity-ω))
          (def (quote Nat) []))
        (Refl.abs (Refl.primShowQName (quote Int))
          (def (quote NatRangeStream)
            (arg (arg-info visible (modality relevant quantity-0))
              (con (quote suc)
                (arg (arg-info visible (modality relevant quantity-ω))
                  (var zero []) ∷ [])) ∷ [])))) ≡ True
  successorDependentSmallPiIndexIsReusable = refl
  @0 erasedUniversePiStillMentionsType :
    isCopyableDataType
      (Refl.pi
        (arg (arg-info visible (modality relevant quantity-0))
          (agda-sort (Refl.set (def (quote lzero) []))))
        (Refl.abs (Refl.primShowQName (quote Int)) (def (quote Int) []))) ≡ False
  erasedUniversePiStillMentionsType = refl

  @0 SetTypeParameterMakesDependentElementBig :
    copyableTelDomains
      ( record { fst = Refl.primShowQName (quote Nat) ; snd =
          arg (arg-info visible (modality relevant quantity-ω))
            (agda-sort (Refl.set (def (quote lzero) []))) }
      ∷ record { fst = Refl.primShowQName (quote Int) ; snd =
          arg (arg-info visible (modality relevant quantity-ω))
            (var zero []) }
      ∷ []) ≡ False ∷ False ∷ []
  SetTypeParameterMakesDependentElementBig = refl

  @0 LargerSetTypeUsesSameOccurrenceBoundary :
    copyableTelDomains
      ( record { fst = Refl.primShowQName (quote Nat) ; snd =
          arg (arg-info visible (modality relevant quantity-ω))
            (agda-sort
              (Refl.set
                (def (quote lsuc)
                  (arg (arg-info visible (modality relevant quantity-ω))
                    (def (quote lzero) []) ∷ [])))) }
      ∷ record { fst = Refl.primShowQName (quote Int) ; snd =
          arg (arg-info visible (modality relevant quantity-ω))
            (var zero []) }
      ∷ []) ≡ False ∷ False ∷ []
  LargerSetTypeUsesSameOccurrenceBoundary = refl

  @0 typeValuesAreNotReusableData :
    isCopyableDataType
      (def (quote List)
        (arg (arg-info hidden (modality relevant quantity-0))
          (agda-sort (Refl.lit zero)) ∷ [])) ≡ False
  typeValuesAreNotReusableData = refl

  @0 typeValuedRuntimeFieldIsNotData :
    auditCopyableDataFields (quote Int) zero [] []
      (Refl.pi
        (arg (arg-info visible (modality relevant quantity-ω))
          (agda-sort (Refl.lit zero)))
        (Refl.abs (Refl.primShowQName (quote Int)) (def (quote Int) []))) ≡ False
  typeValuedRuntimeFieldIsNotData = refl

  isTypeUniverseSort : Refl.Sort -> Bool
  isTypeUniverseSort (Refl.set _) = True
  isTypeUniverseSort (Refl.lit _) = True
  isTypeUniverseSort (Refl.inf _) = True
  isTypeUniverseSort _ = False

  isTypeUniverseTerm : Term -> Bool
  isTypeUniverseTerm (agda-sort sort) = isTypeUniverseSort sort
  isTypeUniverseTerm _ = False

  isDataTypeSig : Refl.Type -> Bool
  isDataTypeSig (Refl.pi (arg _ dom) (Refl.abs _ cod)) =
    auditValType dom && isDataTypeSig cod
  isDataTypeSig (agda-sort sort) = isTypeUniverseSort sort
  isDataTypeSig _ = False

  typeParameterCount : Refl.Type -> Nat
  typeParameterCount (Refl.pi (arg _ dom) (Refl.abs _ cod)) with isLevelTypeDomain dom
  ... | True  = typeParameterCount cod
  ... | False = suc (typeParameterCount cod)
  typeParameterCount _ = zero

  validateDeclaredConstructor : Name -> Name -> TC ⊤
  validateDeclaredConstructor owner ctor =
    getDefinition owner
      >>=TC \ definition -> checkOwner definition
    where
      checkOwner : Definition -> TC ⊤
      checkOwner (data-type _ constructors) =
        if nameMember ctor constructors
          then returnTC tt
          else typeError
            (Refl.nameErr ctor ∷ [])
      checkOwner (record-type recordCtor _) =
        if primQNameEquality ctor recordCtor
          then returnTC tt
          else typeError
            (Refl.nameErr ctor ∷ [])
      checkOwner _ =
        typeError
          (Refl.nameErr owner ∷ [])

  validateCopyableDataConstructors : Name -> Nat -> List Name -> TC ⊤
  validateCopyableDataConstructors _ _ [] = returnTC tt
  validateCopyableDataConstructors owner parameters (ctor ∷ ctors) =
    getType ctor
      >>=TC \ ty ->
        if auditStrictlyPositive owner ty &&
           auditCopyableDataFields owner parameters [] [] ty
          then validateCopyableDataConstructors owner parameters ctors
          else typeError (Refl.nameErr ctor ∷ [])

  validateCopyableDataType : Name -> TC ⊤
  validateCopyableDataType fn =
    getDefinition fn
      >>=TC \ definition -> caseDefinition definition
    where
      caseDefinition : Definition -> TC ⊤
      caseDefinition (data-type parameters cs) =
        getType fn
          >>=TC \ ty ->
            if isDataTypeSig ty
              then validateCopyableDataConstructors fn parameters cs
              else typeError (Refl.nameErr fn ∷ [])
      caseDefinition (record-type ctor _) =
        getType fn
          >>=TC \ ty ->
            if isDataTypeSig ty
              then validateCopyableDataConstructors fn (typeParameterCount ty) (ctor ∷ [])
              else typeError (Refl.nameErr fn ∷ [])
      caseDefinition axiom =
        getType fn
          >>=TC \ ty ->
            if nameMember fn (reusableDataTypes learnerBendManifest) && isTypeUniverseTerm ty
              then returnTC tt
              else typeError (Refl.nameErr fn ∷ [])
      caseDefinition prim-fun =
        getType fn
          >>=TC \ ty ->
            if nameMember fn (reusableDataTypes learnerBendManifest) && isTypeUniverseTerm ty
              then returnTC tt
              else typeError (Refl.nameErr fn ∷ [])
      caseDefinition (function _) =
        typeError (Refl.nameErr fn ∷ [])
      caseDefinition (data-cons _ _) =
        typeError (Refl.nameErr fn ∷ [])

  isTypeHead : Name -> Term -> Bool
  isTypeHead expected (def actual []) = primQNameEquality expected actual
  isTypeHead _ _ = False

  isWordConversionType : Refl.Type -> Bool
  isWordConversionType
    (Refl.pi (arg _ domain) (Refl.abs _ codomain)) =
      (isTypeHead (quote Word) domain && isTypeHead (quote Nat) codomain) ||
      (isTypeHead (quote Nat) domain && isTypeHead (quote Word) codomain)
  isWordConversionType _ = False

  auditPolType : Refl.Type -> Bool
  auditPolType (Refl.pi (arg info d) (Refl.abs _ c)) with isErasedDomain (arg info d)
  ... | True  = auditPolType c
  ... | False = auditValType d && auditPolType c
  auditPolType (var _ es) = auditValTypeArgs es
  auditPolType (def _ es) = auditValTypeArgs es
  auditPolType (con _ es) = auditValTypeArgs es
  auditPolType (lit _)    = True
  auditPolType _          = False

  {-
    A completed helper may be shared; only references into the active path
    constitute a mutual-recursion back edge.
  -}
  auditSingleFn : List Name -> Name -> TC (List Occur × List Name)
  auditSingleFn wl fn =
    getDefinition fn >>=TC caseDef
    where
      caseFunction : Definition -> TC (List Occur × List Name)
      caseFunction (function clauses) =
        getType fn >>=TC \ ty ->
          let (occs , affineOK) = auditTopClauses wl (isPrimitiveCopyBoundary fn) clauses
              refs = appendNames (refsClauses clauses) (refsPolType ty)
              polOK = auditPolType ty
          in if not polOK then
               typeError (Refl.nameErr fn ∷ [])
             else if not affineOK then
               typeError (Refl.nameErr fn ∷ [])
             else returnTC (occs , refs)
      caseFunction _ = typeError (Refl.nameErr fn ∷ [])

      caseDef : Definition -> TC (List Occur × List Name)
      caseDef (function _) =
        Refl.withReconstructed True (getDefinition fn) >>=TC caseFunction
      caseDef (data-type _ cs) =
        if isAgda2HsErasedConstraint fn
          then returnTC ([] , cs)
          else if nameMember fn (reusableDataTypes learnerBendManifest) ||
                  trustedInstance fn
            then validateCopyableDataType fn >>TC returnTC ([] , cs)
            else typeError (Refl.nameErr fn ∷ [])
      caseDef (record-type c _) =
        if nameMember fn (reusableDataTypes learnerBendManifest)
          then validateCopyableDataType fn >>TC returnTC ([] , c ∷ [])
          else typeError (Refl.nameErr fn ∷ [])
      caseDef (data-cons d _) =
        if nameMember d (reusableDataTypes learnerBendManifest) ||
           isAgda2HsErasedConstraint d || trustedInstance d
          then
            (validateDeclaredConstructor d fn >>TC
              (getType fn >>=TC \ ty ->
                if not (auditStrictlyPositive d ty)
                  then typeError (Refl.nameErr fn ∷ [])
                  else returnTC ([] , removeName d (refsPolType ty))))
          else typeError (Refl.nameErr d ∷ [])
      caseDef axiom =
        if trustedAxiom fn || trustedInstance fn
          then returnTC ([] , [])
          else getType fn >>=TC \ ty ->
            if (nameMember fn (reusableDataTypes learnerBendManifest) || isUniverseTypeName fn) && isTypeUniverseTerm ty
              then returnTC ([] , [])
              else typeError (Refl.nameErr fn ∷ [])
      caseDef prim-fun =
        if trustedPrimitive fn
          then returnTC ([] , [])
          else getType fn >>=TC \ ty ->
            if isWordConversionType ty ||
               ((nameMember fn (reusableDataTypes learnerBendManifest) ||
                 isUniverseTypeName fn) && isTypeUniverseTerm ty)
              then returnTC ([] , [])
              else typeError (Refl.nameErr fn ∷ [])

  {-
    The root lists define reachable programs. Every referenced function is
    discovered from reflection output and audited recursively; data types,
    constructors, primitives, axioms, and universes retain category checks.
    Active ancestors remain distinct from completed DAG nodes.
  -}
  mutual
    auditClosure : Nat -> List Name -> List Name -> List Name -> Name -> Name -> TC (List Name)
    auditClosure zero wl seen ancestors owner fn =
      if nameMember fn ancestors
        then typeError (Refl.nameErr fn ∷ [])
      else if nameMember fn seen then returnTC seen
      else if isLeafAllowed wl owner fn then returnTC (fn ∷ seen)
      else typeError (Refl.nameErr (quote learnerBendManifest) ∷ [])
    auditClosure (suc fuel) wl seen ancestors owner fn =
      if nameMember fn ancestors
        then typeError (Refl.nameErr fn ∷ [])
      else if nameMember fn seen then returnTC seen
      else if isLeafAllowed wl owner fn then returnTC (fn ∷ seen)
      else auditSingleFn wl fn >>=TC \ (_ , refs) ->
        auditRefs fuel wl (fn ∷ seen) fn (fn ∷ ancestors) refs

    auditRefs : Nat -> List Name -> List Name -> Name -> List Name -> List Name -> TC (List Name)
    auditRefs _ _ seen _ _ [] = returnTC seen
    auditRefs zero _ _ _ _ (_ ∷ _) =
      typeError (Refl.nameErr (quote learnerBendManifest) ∷ [])
    auditRefs (suc fuel) wl seen owner ancestors (r ∷ rs) =
      if primQNameEquality r owner
        then auditRefs fuel wl seen owner ancestors rs
      else if nameMember r ancestors
        then typeError (Refl.nameErr r ∷ [])
      else auditClosure fuel wl seen ancestors owner r >>=TC \ seen′ ->
        auditRefs fuel wl seen′ owner ancestors rs

  collectAndCheck : Nat -> List Name -> List Name -> List Name -> TC (List Name)
  collectAndCheck zero _ _ (_ ∷ _) =
    typeError (Refl.nameErr (quote learnerBendManifest) ∷ [])
  collectAndCheck _ _ seen [] = returnTC seen
  collectAndCheck (suc fuel) wl seen (fn ∷ queue) =
    auditClosure fuel wl seen [] fn fn >>=TC \ seen′ ->
      collectAndCheck fuel wl seen′ queue

  {-
    Collect runtime roots and their affine certificates in one traversal.
    The original root certificate pass reflected each root a second time.
    auditRefs still checks the identical transitive closure and cycle edges.
  -}
  collectAndCheckRoots :
    Nat -> List Name -> List Name -> List Name ->
    TC (List Name × List BendFunctionCertificate)
  collectAndCheckRoots zero _ _ (_ ∷ _) =
    typeError (Refl.nameErr (quote learnerBendManifest) ∷ [])
  collectAndCheckRoots _ _ seen [] = returnTC (seen , [])
  collectAndCheckRoots (suc fuel) wl seen (fn ∷ roots) =
    auditSingleFn wl fn >>=TC \ (occs , refs) ->
      (if nameMember fn seen then returnTC seen
       else if isLeafAllowed wl fn fn then returnTC (fn ∷ seen)
       else auditRefs fuel wl (fn ∷ seen) fn (fn ∷ []) refs)
      >>=TC \ seen′ ->
        collectAndCheckRoots fuel wl seen′ roots >>=TC \ (closure , certificates) ->
          returnTC
            ( closure
            , mkBendFunctionCertificate fn (mkAffCert occs) ∷ certificates
            )

  isAxiomDefinition : Definition -> Bool
  isAxiomDefinition axiom = True
  isAxiomDefinition _ = False

  checkMetatheoryAxioms : List Name -> TC ⊤
  checkMetatheoryAxioms [] = returnTC tt
  checkMetatheoryAxioms (axiomName ∷ rest) =
    getDefinition axiomName
      >>=TC λ definition ->
        if isAxiomDefinition definition
          then checkMetatheoryAxioms rest
          else typeError
            (Refl.nameErr axiomName ∷ [])

  checkRewriteList : List Name -> TC ⊤
  checkRewriteList [] = returnTC tt
  checkRewriteList (r ∷ rs) =
    if not (isAllowedRewriteRule r)
      then typeError (Refl.nameErr r ∷ [])
      else getType r >>TC checkRewriteList rs

  macro
    deriveBend : Term -> TC ⊤
    deriveBend hole =
      checkMetatheoryAxioms (trustedMetatheoryAxioms learnerBendManifest) >>TC
      checkRewriteList (rewriteRules learnerBendManifest) >>TC
      collectAndCheckRoots 4096 (copyAdapterNames (copyPolicy learnerBendManifest)) [] (runtimeRoots learnerBendManifest) >>=TC \ (closure , roots) ->
        collectAndCheck 4096 (copyAdapterNames (copyPolicy learnerBendManifest)) [] (cotangentRoots learnerBendManifest) >>=TC \ cotangentClosure ->
        quoteTC roots >>=TC \ qRoots ->
        quoteTC closure >>=TC \ qClosure ->
        quoteTC cotangentClosure >>=TC \ qCotangentClosure ->
        quoteTC (rewriteRules learnerBendManifest) >>=TC \ qRewrites ->
        quoteTC (trustedMetatheoryAxioms learnerBendManifest) >>=TC \ qAxioms ->
        quoteTC (metatheorySymbols learnerBendManifest) >>=TC \ qMetatheory ->
          unify hole
            (con (quote mkBendCertificate)
              (arg (arg-info visible (modality relevant quantity-0)) qRoots ∷
               arg (arg-info visible (modality relevant quantity-0)) qClosure ∷
               arg (arg-info visible (modality relevant quantity-0)) qCotangentClosure ∷
               arg (arg-info visible (modality relevant quantity-0)) qRewrites ∷
               arg (arg-info visible (modality relevant quantity-0)) qAxioms ∷
               arg (arg-info visible (modality relevant quantity-0)) qMetatheory ∷ []))

open ReflectionAudit public

@0 learnerBendCertificate : BendCertificate
learnerBendCertificate = deriveBend
