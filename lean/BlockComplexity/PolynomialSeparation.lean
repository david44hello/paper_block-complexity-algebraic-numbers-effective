/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import BlockComplexity.Liouville
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic
/-! # Separation from lower-degree integral polynomials via the resultant -/
@[expose] public section
noncomputable section
namespace BlockComplexity
open Polynomial Finset

private theorem eval_bound (g : ℤ[X]) (z : ℂ) :
    ‖(g.map (Int.castRingHom ℂ)).eval z‖ ≤ weight g * (max 1 ‖z‖)^g.natDegree := by
  rw [eval_map,eval₂_eq_sum_range]
  apply (norm_sum_le ..).trans
  have e : (weight g:ℝ) = ∑ k ∈ range (g.natDegree+1), ‖(g.coeff k:ℂ)‖ := by simp [weight]
  rw [e,sum_mul]; apply sum_le_sum; intro k hk
  simp only [eq_intCast,norm_mul,norm_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) _).trans
    (pow_le_pow_right₀ (le_max_left ..) (Nat.le_of_lt_succ (mem_range.mp hk)))

/-- At a root of an irreducible integral polynomial f, any nonzero integral
polynomial g of smaller degree has the displayed positive lower bound. Degree
two gives the obstruction in the continued-fraction argument. -/
theorem polynomial_separation (f g : ℤ[X]) (irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (hg : g≠0) (deg : g.natDegree < f.natDegree) (z : ℂ) (root : f.aeval z=0) :
    1 ≤ (weight f:ℝ)^g.natDegree * (weight g:ℝ)^(f.natDegree-1) * ‖g.aeval z‖ := by
  classical
  let F := f.map (Int.castRingHom ℂ)
  let G := g.map (Int.castRingHom ℂ)
  have fn : f≠0 := by intro e; simp [e] at deg
  have Fdeg : F.natDegree=f.natDegree := natDegree_map_eq_of_injective Int.cast_injective _
  have Gdeg : G.natDegree=g.natDegree := natDegree_map_eq_of_injective Int.cast_injective _
  have rq (p : ℤ[X]) : (p.map (Int.castRingHom ℚ)).natDegree=p.natDegree := natDegree_map_eq_of_injective Int.cast_injective _
  have cop : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)) := irr.coprime_iff_not_dvd.mpr (show ¬ f.map (Int.castRingHom ℚ) ∣ g.map (Int.castRingHom ℚ) from by
    intro h
    have le := natDegree_le_of_dvd h ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr hg)
    rw [rq,rq] at le
    omega)
  have nz : resultant f g ≠ 0 := by
    intro e
    have r : resultant (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ))=0 := by
      rw [rq,rq,resultant_map_map,e,map_zero]
    exact (resultant_eq_zero_iff.mp r).2 cop
  have res : ((resultant f g:ℤ):ℂ)=F.leadingCoeff^g.natDegree*(F.roots.map G.eval).prod := by
    have h := resultant_eq_prod_eval F G g.natDegree Gdeg.le (IsAlgClosed.splits F)
    rw [Fdeg] at h
    exact (resultant_map_map f g f.natDegree g.natDegree (Int.castRingHom ℂ)).symm.trans h
  have rz : z∈F.roots := (mem_roots ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr fn)).mpr (by simpa [F,IsRoot.def,eval_map,aeval_def] using root)
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem rz
  let V (z : ℂ) := max 1 ‖z‖
  have nn (s : Multiset ℂ) : 0 ≤ (s.map V).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simpa only [Multiset.map_cons,Multiset.prod_cons,V] using mul_nonneg (zero_le_one.trans (le_max_left 1 ‖a‖)) ih
  have bound (s : Multiset ℂ) : ‖(s.map G.eval).prod‖ ≤ (weight g:ℝ)^s.card * ((s.map V).prod)^g.natDegree := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,norm_mul,pow_succ,mul_pow]
      apply (mul_le_mul (eval_bound g a) ih (norm_nonneg _) (by positivity)).trans_eq
      ring
  have degree : s.card=f.natDegree-1 := by
    have h := (IsAlgClosed.splits F).natDegree_eq_card_roots
    rw [Fdeg,hs,Multiset.card_cons] at h; omega
  have mm : ‖F.leadingCoeff‖*(s.map V).prod ≤ weight f := calc
    _ ≤ F.mahlerMeasure := by
      rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,hs,Multiset.map_cons,Multiset.prod_cons]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact le_mul_of_one_le_left (nn s) (le_max_left ..)
    _ ≤ _ := F.mahlerMeasure_le_sum_norm_coeff.trans_eq (by
      rw [sum_eq_of_subset (fun _ (a : ℂ) => ‖a‖) (fun _ => norm_zero) (s := range (f.natDegree+1))]
      · simp [F,weight]
      · intro k hk; exact mem_range.mpr (by have := le_natDegree_of_mem_supp k hk; omega))
  have ge : (1:ℝ) ≤ ‖((resultant f g:ℤ):ℂ)‖ := by
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs nz
  rw [res,hs,Multiset.map_cons,Multiset.prod_cons,norm_mul,norm_mul,norm_pow] at ge
  have B := bound s
  rw [degree] at B
  calc
    1 ≤ _ := ge
    _ ≤ ‖F.leadingCoeff‖^g.natDegree*(‖G.eval z‖*((weight g:ℝ)^(f.natDegree-1)*((s.map V).prod)^g.natDegree)) := by gcongr
    _ = (‖F.leadingCoeff‖*(s.map V).prod)^g.natDegree * (weight g:ℝ)^(f.natDegree-1)*‖G.eval z‖ := by rw [mul_pow]; ring
    _ ≤ _ := by
      rw [show g.aeval z=G.eval z from (eval_map ..).symm]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (nn s)) mm _

end BlockComplexity
