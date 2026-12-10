/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import BlockComplexity.Certificates
import Mathlib.Tactic
/-! # Primitive three-coordinate point and product estimate for the large-period branch -/
@[expose] public section
noncomputable section
namespace BlockComplexity
open Finset

theorem primitive_stammer_point (x : ℝ) (b : ℕ) [NeZero b] (hb : 1<b)
    {r s t : ℕ} (st : Stammers (digits x b) r s t) :
    ∃ q : ℕ, ∃ P : ℤ, 0<q ∧ q ∣ b^r ∧ IsCoprime (q:ℤ) P ∧
      (P:ℝ)/(q*(b^s-1:ℕ)) = (numerator ⌊x⌋ (digits x b) r s:ℝ)/(b^r*(b^s-1):ℕ) ∧
      (let X := ((q*b^s:ℕ):ℝ)
       let Y := (q:ℝ)
       let Z := (P:ℝ)
       X*Y*|x*(X-Y)-Z| *
          ((∏ l ∈ b.primeFactors, padicNorm l ((q*b^s:ℕ):ℚ)*padicNorm l (q:ℚ)*padicNorm l (P:ℚ):ℚ):ℝ)
          ≤ ((b:ℝ)^t)⁻¹) := by
  let B := numerator ⌊x⌋ (digits x b) r s
  let R := b^r
  let K := b^s-1
  let γ := Rat.divInt B R
  let q := γ.den
  let P := γ.num
  have hd : q∣R := Int.natCast_dvd_natCast.mp (Rat.den_dvd B R)
  have hq : 0<q := γ.den_pos
  have hr : 0<R := pow_pos (by omega) _
  have kpos : 0<K := Nat.sub_pos_of_lt (Nat.one_lt_pow st.1.ne' hb)
  have hkr : (K:ℝ)=(b:ℝ)^s-1 := by simp [K,Nat.cast_sub (Nat.one_lt_pow st.1.ne' hb).le]
  have frac : (P:ℝ)/q=(B:ℝ)/R := by
    change (γ.num:ℝ)/γ.den=_; rw [← Rat.cast_def]; simp [γ,Rat.divInt_eq_div]
  have ratio : (P:ℝ)/((q:ℝ)*K)=(B:ℝ)/((R:ℝ)*K) := by rw [← div_div,← div_div,frac]
  refine ⟨q,P,hq,hd,(Int.isCoprime_iff_nat_coprime.mpr (by simpa [q,P] using γ.reduced) : IsCoprime P (q:ℤ)).symm,?_,?_⟩
  · simpa only [Nat.cast_mul] using ratio
  have close := (periodic_approximation ⌊x⌋ _ hb st).2.2
  rw [real_from_digits x b hb] at close
  change |x-(B:ℝ)/((R*K:ℕ):ℝ)| ≤ _ at close
  rw [Nat.cast_mul,← ratio] at close
  have qp : (0:ℝ)<q := by exact_mod_cast hq
  have kp : (0:ℝ)<K := by exact_mod_cast kpos
  have bound : |x*((q*b^s:ℕ):ℝ)-x*q-P| ≤ ((b:ℝ)^t)⁻¹ := calc
    _ = (q:ℝ)*K*|x-(P:ℝ)/(q*K)| := by
      rw [← abs_of_pos (mul_pos qp kp),← abs_mul]; congr 1
      rw [abs_of_pos (mul_pos qp kp)] <;> push_cast
      field_simp [qp.ne',kp.ne'] <;> rw [hkr] <;> ring
    _ ≤ ((b:ℝ)^r*(b:ℝ)^s)*((b:ℝ)^(r+s+t))⁻¹ := by
      apply mul_le_mul _ close (abs_nonneg _) (by positivity)
      exact mul_le_mul (by exact_mod_cast Nat.le_of_dvd hr hd) (by rw [hkr]; linarith) kp.le (by positivity)
    _ = _ := by rw [pow_add,pow_add]; field_simp
  have smooth (u : ℕ) (hu : 0<u) (h : u ∣ b^(r+s)) :
      ∏ l ∈ b.primeFactors,padicNorm l (u:ℚ) = (u:ℚ)⁻¹ :=
    smooth_product hu (by omega) (fun l hl dv => hl.dvd_of_dvd_pow (dv.trans h))
  have sq := smooth q hq (hd.trans (pow_dvd_pow b (by omega : r≤r+s)))
  have qsp : 0<q*b^s := Nat.mul_pos hq (pow_pos (by omega) _)
  have sx := smooth (q*b^s) qsp (by rw [pow_add]; exact mul_dvd_mul_right hd _)
  have pp : (∏ l ∈ b.primeFactors,padicNorm l (P:ℚ)) ≤ 1 := by
    simpa using prod_le_prod₀ (s := b.primeFactors) (g := fun _ => (1:ℚ))
      (fun l _ => padicNorm.nonneg (p := l) (P:ℚ)) (fun l hl => by
        letI : Fact l.Prime := ⟨Nat.prime_of_mem_primeFactors hl⟩; exact padicNorm.of_int P)
  dsimp only
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,sq,sx]
  push_cast
  let T := (b:ℝ)^s
  have tp : 0<T := by dsimp [T]; positivity
  have eq : |x*(q*T-q)-P|=|x*((q*b^s:ℕ):ℝ)-x*q-P| := by dsimp [T]; push_cast; congr 1; ring
  change q*T*q*|x*(q*T-q)-P| * (((q:ℝ)*T)⁻¹ * (q:ℝ)⁻¹ * _) ≤ _
  rw [eq]
  have ep : (((∏ l ∈ b.primeFactors,padicNorm l (P:ℚ)):ℚ):ℝ) ≤ 1 := by exact_mod_cast pp
  convert (mul_le_of_le_one_right (abs_nonneg _) ep).trans bound using 1 <;> push_cast <;> field_simp [qp.ne',tp.ne'] <;> ring

end BlockComplexity
