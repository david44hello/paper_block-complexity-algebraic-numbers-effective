/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import BlockComplexity.Radix
public import BlockComplexity.PrimePart
public import BlockComplexity.Liouville
public import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace BlockComplexity
open Finset Polynomial

/-- Reduced numerator/denominator, local prime saving, and error bound from
the actual digits. No separation assumption is used. -/
theorem reduced_stammer (x : ℝ) (b : ℕ) [NeZero b] (hb : 1<b) {r s t : ℕ}
    (st : Stammers (digits x b) r s t) :
    ∃ p : ℤ, ∃ q : ℕ, 0<q ∧ IsCoprime p (q:ℤ) ∧ q ∣ b^r*(b^s-1) ∧
      q<b^(r+s) ∧ |x-(p:ℝ)/q| ≤ ((b:ℝ)^(r+s+t))⁻¹ ∧
      (q:ℚ)*(∏ l ∈ b.primeFactors,padicNorm l (q:ℚ)) ≤ (b^s-1:ℕ) := by
  let B := numerator ⌊x⌋ (digits x b) r s
  let D := b^r*(b^s-1)
  let β := Rat.divInt B D
  obtain ⟨pos,_,close⟩ := periodic_approximation ⌊x⌋ (digits x b) hb st
  have dvd : β.den ∣ D := Int.natCast_dvd_natCast.mp (Rat.den_dvd B D)
  have hq : β.den<b^(r+s) := lt_of_le_of_lt (Nat.le_of_dvd pos dvd) (by
    rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left (Nat.sub_one_lt ((pow_pos (by omega : 0<b) s).ne')) (pow_pos (by omega) r))
  have eq : (β.num:ℝ)/β.den = (B:ℝ)/D := by
    rw [← Rat.cast_def]; simp [β,Rat.divInt_eq_div]
  refine ⟨β.num,β.den,β.den_pos,Int.isCoprime_iff_nat_coprime.mpr (by simpa using β.reduced),dvd,hq,?_,denominator_saving hb st.1 β.den_pos dvd⟩
  simpa only [eq,real_from_digits x b hb] using close

/-- Liouville's unconditional bound on every stammer, in multiplicative
form before taking logarithms. The actual reduced denominator appears. -/
theorem stammer_length_bound (f : ℤ[X]) (irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (deg : 2 ≤ f.natDegree) (x : ℝ) (root : f.aeval x=0) (b : ℕ) [NeZero b] (hb : 1<b)
    {r s t : ℕ} (st : Stammers (digits x b) r s t) :
    ∃ p : ℤ, ∃ q : ℕ, 0<q ∧ IsCoprime p (q:ℤ) ∧ q ∣ b^r*(b^s-1) ∧ q<b^(r+s) ∧
      |x-(p:ℝ)/q| ≤ ((b:ℝ)^(r+s+t))⁻¹ ∧
      (b:ℝ)^(r+s+t) ≤ f.natDegree*(2*(weight f:ℝ))^f.natDegree*(q:ℝ)^f.natDegree := by
  obtain ⟨p,q,hq,copr,dvd,lt,err,_⟩ := reduced_stammer x b hb st
  refine ⟨p,q,hq,copr,dvd,lt,err,?_⟩
  have le := (rational_separation f irr deg x root p q hq).trans (mul_le_mul_of_nonneg_left err (by positivity))
  rwa [← div_eq_mul_inv,one_le_div (by positivity)] at le

/-- For every length n the complete archimedean and p-adic certificate can
be selected with preperiod plus period at most the true block complexity. -/
theorem complexity_certificate (f : ℤ[X]) (irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (deg : 2 ≤ f.natDegree) (x : ℝ) (root : f.aeval x=0) (b n : ℕ) [NeZero b] (hb : 1<b) :
    ∃ r s : ℕ, r+s≤complexity (digits x b) n ∧ Stammers (digits x b) r s n ∧
      ∃ p : ℤ, ∃ q : ℕ, 0<q ∧ IsCoprime p (q:ℤ) ∧ q ∣ b^r*(b^s-1) ∧ q<b^(r+s) ∧
        |x-(p:ℝ)/q| ≤ ((b:ℝ)^(r+s+n))⁻¹ ∧
        (q:ℚ)*(∏ l ∈ b.primeFactors,padicNorm l (q:ℚ)) ≤ (b^s-1:ℕ) ∧
        (b:ℝ)^(r+s+n) ≤ f.natDegree*(2*(weight f:ℝ))^f.natDegree*(q:ℝ)^f.natDegree := by
  obtain ⟨r,s,le,st⟩ := complexity_stammer (digits x b) n
  obtain ⟨p,q,hq,hc,hd,hl,he,hn⟩ := stammer_length_bound f irr deg x root b hb st
  exact ⟨r,s,le,st,p,q,hq,hc,hd,hl,he,denominator_saving hb st.1 hq hd,hn⟩

end BlockComplexity
