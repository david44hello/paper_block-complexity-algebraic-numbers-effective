/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Explicit Liouville inequality with the coefficient one-norm -/

@[expose] public section
noncomputable section
namespace BlockComplexity
open Polynomial Finset

def weight (f : ℤ[X]) := ∑ k ∈ range (f.natDegree+1), (f.coeff k).natAbs

private theorem weight_real (f : ℤ[X]) : (weight f:ℝ) =
    ∑ k ∈ range (f.natDegree+1), |(f.coeff k:ℝ)| := by simp [weight]

theorem root_bound {f : ℤ[X]} (hf : f≠0) {x : ℝ} (root : f.aeval x=0) :
    1 ≤ weight f ∧ |x| ≤ weight f := by
  let d := f.natDegree
  have lead : (1:ℝ) ≤ |(f.coeff d:ℝ)| := by
    exact_mod_cast Int.one_le_abs ((coeff_natDegree (p := f)) ▸ leadingCoeff_ne_zero.mpr hf)
  have sum : (weight f:ℝ) = (∑ k ∈ range d, |(f.coeff k:ℝ)|)+|(f.coeff d:ℝ)| := by
    rw [weight_real,sum_range_succ]
  have pos : (1:ℝ) ≤ weight f := by rw [sum]; linarith [sum_nonneg (s := range d) (fun i _ => abs_nonneg (f.coeff i:ℝ))]
  refine ⟨by exact_mod_cast pos,?_⟩
  by_cases low : |x|≤1
  · exact low.trans pos
  have hx : 1 ≤ |x| := by linarith
  have dz : d ≠ 0 := by
    intro h
    rw [aeval_def,eval₂_eq_sum_range,show f.natDegree=0 from h] at root
    simp at root
    rw [h,root] at lead; norm_num at lead
  have top : (f.coeff d:ℝ)*x^d = -(∑ k ∈ range d, (f.coeff k:ℝ)*x^k) := by
    rw [aeval_def,eval₂_eq_sum_range,sum_range_succ] at root
    simpa [d,eq_neg_iff_add_eq_zero,add_comm] using root
  have h : |x|^d ≤ (weight f:ℝ)*|x|^(d-1) := calc
    _ ≤ |(f.coeff d:ℝ)| *|x|^d := le_mul_of_one_le_left (by positivity) lead
    _ = |∑ k ∈ range d, (f.coeff k:ℝ)*x^k| := by rw [← abs_pow,← abs_mul,top,abs_neg]
    _ ≤ _ := abs_sum_le_sum_abs .. 
    _ ≤ ∑ k ∈ range d, |(f.coeff k:ℝ)| *|x|^(d-1) := by
      apply sum_le_sum; intro k hk
      rw [abs_mul,abs_pow]; gcongr
      exact Nat.le_sub_one_of_lt (mem_range.mp hk)
    _ ≤ _ := by rw [← sum_mul,sum]; gcongr; exact le_add_of_nonneg_right (abs_nonneg _)
  have e : |x|^d=|x|^(d-1)*|x| := by rw [← pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr dz)]
  rw [e] at h
  exact le_of_mul_le_mul_left (a := |x|^(d-1)) (by simpa [mul_comm,mul_left_comm] using h) (pow_pos (by linarith) _)

private theorem eval_lipschitz (f : ℤ[X]) (x y R : ℝ) (hR : 1 ≤ R) (hx : |x|≤R) (hy : |y|≤R) :
    |f.aeval x-f.aeval y| ≤ |x-y| *f.natDegree*(weight f:ℝ)*R^(f.natDegree-1) := by
  rw [aeval_def,aeval_def,eval₂_eq_sum_range,eval₂_eq_sum_range,← sum_sub_distrib]
  calc
    _ ≤ _ := abs_sum_le_sum_abs ..
    _ ≤ ∑ k ∈ range (f.natDegree+1), |(f.coeff k:ℝ)| * (|x-y| *f.natDegree*R^(f.natDegree-1)) := by
      apply sum_le_sum; intro k hk
      simp only [← mul_sub,abs_mul,eq_intCast]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have le : k≤f.natDegree := Nat.le_of_lt_succ (mem_range.mp hk)
      apply (abs_pow_sub_pow_le x y k).trans
      gcongr
      exact (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg x)) (max_le hx hy) _).trans (pow_le_pow_right₀ hR (Nat.sub_le_sub_right le 1))
    _ = _ := by rw [← sum_mul,← weight_real]; ring

theorem rational_separation (f : ℤ[X]) (irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (deg : 2 ≤ f.natDegree) (x : ℝ) (root : f.aeval x=0) (p : ℤ) (q : ℕ) (hq : 0<q) :
    1 ≤ f.natDegree * (2*(weight f:ℝ))^f.natDegree * (q:ℝ)^f.natDegree * |x-p/q| := by
  have fn : f≠0 := by intro h; simp [h] at deg
  obtain ⟨wp,rootb⟩ := root_bound fn root
  have w1 : (1:ℝ) ≤ weight f := by exact_mod_cast wp
  have d1 : (1:ℝ) ≤ f.natDegree := by exact_mod_cast (by omega : 1 ≤ f.natDegree)
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  let y := (p:ℝ)/q
  by_cases near : |x-y|≤1
  · have yb : |y|≤2*(weight f:ℝ) := by
      have h := abs_sub_le x y 0
      have h' := abs_sub_le y x 0
      rw [sub_zero,sub_zero,abs_sub_comm y x] at h'; linarith
    have value := eval_lipschitz f x y (2*weight f) (by linarith) (by linarith) yb
    rw [root,zero_sub,abs_neg] at value
    let Q := f.map (Int.castRingHom ℚ)
    have nr : Q.eval ((p:ℚ)/q) ≠ 0 := irr.not_isRoot_of_natDegree_ne_one (by
      rw [natDegree_map_eq_of_injective Int.cast_injective]; omega)
    let z := (f.scaleRoots (q:ℤ)).eval p
    have evalZ (K : Type) [Field K] [CharZero K] :
        (z:K)=(q:K)^f.natDegree * f.eval₂ (Int.castRingHom K) ((p:K)/q) := by
      have h := f.scaleRoots_eval₂_mul (Int.castRingHom K) ((p:K)/q) (q:ℤ)
      have e : (q:K)*((p:K)/q)=p := by field_simp [show (q:K)≠0 by exact_mod_cast hq.ne']
      simp only [eq_intCast,Int.cast_natCast,e] at h
      exact (Polynomial.eval₂_at_apply (p := f.scaleRoots (q:ℤ)) (Int.castRingHom K) p).symm.trans h
    have ze : (z:ℝ)=(q:ℝ)^f.natDegree*f.aeval y := evalZ ℝ
    have nz : z≠0 := by
      intro eq
      have h := evalZ ℚ
      rw [eq,Int.cast_zero] at h
      apply nr
      dsimp only [Q]; rw [eval_map]
      exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (by positivity))
    have one : (1:ℝ) ≤ (q:ℝ)^f.natDegree*|f.aeval y| := by
      have h : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs nz
      simpa [ze,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ)≤q)] using h
    have bound : (weight f:ℝ)*(2*weight f)^(f.natDegree-1) ≤ (2*weight f)^f.natDegree := by
      conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1≤f.natDegree),pow_succ]
      rw [mul_comm]; gcongr; linarith
    calc
      1 ≤ _ := one
      _ ≤ (q:ℝ)^f.natDegree*(|x-y| *f.natDegree*(weight f)*(2*weight f)^(f.natDegree-1)) := by gcongr
      _ ≤ _ := by
        change _ ≤ _*|x-y|; nlinarith [mul_le_mul_of_nonneg_left bound (show 0≤(q:ℝ)^f.natDegree*(|x-y| *f.natDegree) by positivity)]
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le d1 (one_le_pow₀ (by linarith : (1:ℝ)≤2*weight f))) (one_le_pow₀ q1)) (le_of_not_ge near)

end BlockComplexity
