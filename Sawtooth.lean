import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The finite cyclic algebra in EV_Trapper's "An Exact Endomorphism-Based Reduction
of the Triple-Scalar Wiener-Norm Fourier Bound" (8 December 2026), Theorem 1
and the pointwise identities in sections 4 and 4.3. No Fourier estimates.
-/

namespace Sawtooth

section General

variable {n : ℕ} [NeZero n]

/-- Sum of the three canonical (nonnegative) representatives. -/
def residueSum (lambda d : ZMod n) : ℕ :=
  d.val + (lambda * d).val + (lambda ^ 2 * d).val

omit [NeZero n] in
/-- The modular relation makes multiplication by the multiplier injective at zero.
It does not require the modulus to be prime. -/
theorem multiplier_mul_ne_zero {lambda d : ZMod n}
    (hlambda : lambda ^ 2 + lambda + 1 = 0) (hd : d ≠ 0) : lambda * d ≠ 0 := by
  intro h
  have invIdentity : (-(lambda + 1)) * lambda = 1 := by
    linear_combination -hlambda
  apply hd
  calc
    d = ((-(lambda + 1)) * lambda) * d := by rw [invIdentity, one_mul]
    _ = 0 := by rw [mul_assoc, h, mul_zero]

/-- Theorem 1, residue restriction. Oddness is only needed for the parity step. -/
theorem residueSum_cases {lambda d : ZMod n} (hlambda : lambda ^ 2 + lambda + 1 = 0) (hd : d ≠ 0) :
    residueSum lambda d = n ∨ residueSum lambda d = 2 * n := by
  have hcast : ((residueSum lambda d : ℕ) : ZMod n) = 0 := by
    simp only [residueSum, Nat.cast_add, ZMod.natCast_zmod_val]
    calc
      d + lambda * d + lambda ^ 2 * d = (lambda ^ 2 + lambda + 1) * d := by ring
      _ = 0 := by rw [hlambda, zero_mul]
  have hpos : 0 < residueSum lambda d := by
    have hz : d.val ≠ 0 := fun h => hd ((ZMod.val_eq_zero d).mp h)
    unfold residueSum
    omega
  have hlt : residueSum lambda d < 3 * n := by
    have h0 := ZMod.val_lt d
    have h1 := ZMod.val_lt (lambda * d)
    have h2 := ZMod.val_lt (lambda ^ 2 * d)
    unfold residueSum
    omega
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff (residueSum lambda d) n).mp hcast
  have hqpos : 0 < q := by
    by_contra h
    have hz : q = 0 := by omega
    rw [hz, mul_zero] at hq
    omega
  have hqlt : q < 3 := by
    by_contra h
    have hle : 3 ≤ q := by omega
    have hmul := Nat.mul_le_mul_left n hle
    omega
  have hcases : q = 1 ∨ q = 2 := by omega
  rcases hcases with h | h
  · left
    simpa [h] using hq
  · right
    simpa [h, Nat.mul_comm] using hq

/-- The original parity function is defined at every scalar, including zero. -/
def parity (lambda d : ZMod n) : ℚ :=
  (-1) ^ residueSum lambda d

/-- Centered sawtooth, with value zero at the origin. -/
def saw (d : ZMod n) : ℚ :=
  if d = 0 then 0 else 2 * (d.val : ℚ) / (n : ℚ) - 1

/-- The parity function on nonzero inputs, extended by zero. -/
def parityZero (lambda d : ZMod n) : ℚ :=
  if d = 0 then 0 else parity lambda d

/-- The correction for retaining the original value at the origin. -/
def deltaZero (d : ZMod n) : ℚ :=
  if d = 0 then 1 else 0

/-- Theorem 1, affine expression for parity on nonzero inputs. -/
theorem parity_eq_affine {lambda d : ZMod n} (hn : Odd n)
    (hlambda : lambda ^ 2 + lambda + 1 = 0) (hd : d ≠ 0) :
    parity lambda d = 2 * (residueSum lambda d : ℚ) / (n : ℚ) - 3 := by
  have hnNat : n ≠ 0 := NeZero.ne n
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hnNat
  have hs : (-1 : ℚ) ^ n = -1 := hn.neg_one_pow
  rcases residueSum_cases hlambda hd with h | h
  · rw [parity, h, hs]
    field_simp [hnQ]; ring
  · rw [parity, h, two_mul, pow_add, hs]
    push_cast
    field_simp [hnQ]; ring

/-- Section 4, pointwise identity on the punctured scalar domain. -/
theorem parity_eq_saws {lambda d : ZMod n} (hn : Odd n)
    (hlambda : lambda ^ 2 + lambda + 1 = 0) (hd : d ≠ 0) :
    parity lambda d = saw d + saw (lambda * d) + saw (lambda ^ 2 * d) := by
  have h1 := multiplier_mul_ne_zero hlambda hd
  have h2 : lambda ^ 2 * d ≠ 0 := by
    rw [pow_two, mul_assoc]
    exact multiplier_mul_ne_zero hlambda h1
  rw [parity_eq_affine hn hlambda hd]
  simp only [residueSum, Nat.cast_add, saw, ite_eq_right hd, ite_eq_right h1, ite_eq_right h2]
  ring

/-- Everywhere version for the zero extension used in section 4.2. -/
theorem parityZero_eq_saws {lambda : ZMod n} (hn : Odd n)
    (hlambda : lambda ^ 2 + lambda + 1 = 0) (d : ZMod n) :
    parityZero lambda d = saw d + saw (lambda * d) + saw (lambda ^ 2 * d) := by
  by_cases hd : d = 0
  · subst d
    simp [parityZero, saw]
  · simpa only [parityZero, ite_eq_right hd] using parity_eq_saws hn hlambda hd

/-- Section 4.3, everywhere identity with original value 1 at the origin. -/
theorem parity_eq_saws_add_delta {lambda : ZMod n} (hn : Odd n)
    (hlambda : lambda ^ 2 + lambda + 1 = 0) (d : ZMod n) :
    parity lambda d = saw d + saw (lambda * d) + saw (lambda ^ 2 * d) + deltaZero d := by
  by_cases hd : d = 0
  · subst d
    simp [parity, residueSum, saw, deltaZero]
  · simpa [deltaZero, hd] using parity_eq_saws hn hlambda hd

end General

/-- Group order, not the characteristic of the curve's base field. -/
def curveOrder : ℕ :=
  0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

/-- Scalar GLV parameter as listed in libsecp256k1. -/
def multiplierNat : ℕ :=
  0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72

instance : NeZero curveOrder := ⟨by decide⟩

def multiplier : ZMod curveOrder := multiplierNat

theorem curveOrder_odd : Odd curveOrder :=
  ⟨(curveOrder - 1) / 2, by decide⟩

/-- Arithmetic certificate for the imported public scalar constant. -/
theorem multiplier_relation : multiplier ^ 2 + multiplier + 1 = 0 := by
  have hdiv : curveOrder ∣ multiplierNat ^ 2 + multiplierNat + 1 :=
    Nat.dvd_of_mod_eq_zero (by decide)
  have hc := (ZMod.natCast_eq_zero_iff (multiplierNat ^ 2 + multiplierNat + 1)
    curveOrder).mpr hdiv
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, multiplier] using hc

theorem secp256k1_residueSum_cases (d : ZMod curveOrder) (hd : d ≠ 0) :
    residueSum multiplier d = curveOrder ∨ residueSum multiplier d = 2 * curveOrder :=
  residueSum_cases multiplier_relation hd

theorem secp256k1_parity_eq_affine (d : ZMod curveOrder) (hd : d ≠ 0) :
    parity multiplier d = 2 * (residueSum multiplier d : ℚ) / (curveOrder : ℚ) - 3 :=
  parity_eq_affine curveOrder_odd multiplier_relation hd

theorem secp256k1_parityZero_eq_saws (d : ZMod curveOrder) :
    parityZero multiplier d = saw d + saw (multiplier * d) + saw (multiplier ^ 2 * d) :=
  parityZero_eq_saws curveOrder_odd multiplier_relation d

theorem secp256k1_parity_eq_saws_add_delta (d : ZMod curveOrder) :
    parity multiplier d =
      saw d + saw (multiplier * d) + saw (multiplier ^ 2 * d) + deltaZero d :=
  parity_eq_saws_add_delta curveOrder_odd multiplier_relation d

section SmallExamples

local instance : NeZero (7 : ℕ) := ⟨by decide⟩
local instance : NeZero (49 : ℕ) := ⟨by decide⟩

example : parity (2 : ZMod 7) 1 = -1 := by decide
example : parity (2 : ZMod 7) 3 = 1 := by decide
example : parityZero (2 : ZMod 7) 0 = 0 := by decide
example : parity (2 : ZMod 7) 0 = 1 := by decide
example (d : ZMod 49) :
    parity (18 : ZMod 49) d = saw d + saw (18 * d) + saw (18 ^ 2 * d) + deltaZero d :=
  parity_eq_saws_add_delta ⟨24, by decide⟩ (by decide) d

end SmallExamples

end Sawtooth

#print axioms Sawtooth.parity_eq_affine
#print axioms Sawtooth.multiplier_relation
#print axioms Sawtooth.secp256k1_parity_eq_affine
#print axioms Sawtooth.secp256k1_residueSum_cases
#print axioms Sawtooth.secp256k1_parityZero_eq_saws
#print axioms Sawtooth.secp256k1_parity_eq_saws_add_delta
