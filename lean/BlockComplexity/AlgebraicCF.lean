/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import BlockComplexity.PolynomialSeparation
public import BlockComplexity.Gauss
import Mathlib.Tactic
/-! # A Diophantine limit on regular continued-fraction stammers -/
@[expose] public section
noncomputable section
namespace BlockComplexity.CF
open Polynomial Finset

/-- For an algebraic irrational of degree at least three, the denominator
at the end of any actual stammer is bounded explicitly in terms of the two
shorter continuants and the defining polynomial. -/
theorem algebraic_stammer_denominator (f : ℤ[X]) (irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (deg : 3≤f.natDegree) (x : ℝ) (root : f.aeval x=0) (xi : Irrational x)
    (hx : x∈Set.Ioo (0:ℝ) 1) (w u v : List ℕ+) (hu : u≠[])
    (repeatPrefix : ∃ k rem, v++rem=(List.replicate k u).flatten)
    (prefix_eq : partialWord x (w++u++v).length=w++u++v) :
    (wordMatrix (w++u++v) 1 1:ℝ)^2 ≤ (weight f:ℝ)^2 *
      (12*(wordMatrix w 1 1:ℝ)*wordMatrix (w++u) 1 1)^f.natDegree := by
  classical
  obtain ⟨t,ht,_,he⟩ := gauss_cylinder x xi hx (w++u++v).length
  rw [prefix_eq] at he
  obtain ⟨β,hβ,A,B,C,nz,hroot,coeff,approx⟩ := periodic_quadratic_prefix w u v hu repeatPrefix ⟨ht.1.le,ht.2.le⟩
  rw [he] at approx
  let H := 4*(wordMatrix w 1 1:ℝ)*wordMatrix (w++u) 1 1
  let Q := (wordMatrix (w++u++v) 1 1:ℝ)
  have qp : 0<Q := by dsimp [Q]; exact_mod_cast qpos (w++u++v)
  have Hpos : 0≤H := by dsimp [H]; have := qpos w; have := qpos (w++u); positivity
  have bnd (k : ℤ) (h : k ∈ ({A,B,C}:Finset ℤ)) : |(k:ℝ)| ≤ H := by dsimp [H]; exact_mod_cast coeff k h
  let g : ℤ[X] := monomial 2 A + monomial 1 B + monomial 0 C
  have c0 : g.coeff 0=C := by simp only [g,coeff_add,coeff_monomial]; norm_num
  have c1 : g.coeff 1=B := by simp only [g,coeff_add,coeff_monomial]; norm_num
  have c2 : g.coeff 2=A := by simp only [g,coeff_add,coeff_monomial]; norm_num
  have gn : g≠0 := by intro e; rw [e] at c0 c1 c2; simp only [coeff_zero] at c0 c1 c2; tauto
  have dg : g.natDegree≤2 := natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le (natDegree_monomial_le A) ((natDegree_monomial_le B).trans (by decide)))
    ((natDegree_monomial_le C).trans (by decide))
  have ws : (weight g:ℝ) ≤ 3*H := by
    rw [show (weight g:ℝ)=∑ k ∈ range (g.natDegree+1), |(g.coeff k:ℝ)| by simp [weight]]
    calc
      _ ≤ ∑ k ∈ range 3, |(g.coeff k:ℝ)| := by
        apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega)); intros; positivity
      _ ≤ _ := by simp only [sum_range_succ,sum_range_zero,c0,c1,c2,zero_add]; linarith [bnd A (by simp),bnd B (by simp),bnd C (by simp)]
  let F := (A:ℝ)*x^2+B*x+C
  have ev : g.aeval (x:ℂ)=(F:ℂ) := by dsimp [g,F]; simp [aeval_monomial,pow_two]
  have rC : f.aeval (x:ℂ)=0 := by
    have h := congrArg Complex.ofRealHom root
    rw [aeval_def,hom_eval₂, map_zero] at h
    rwa [show Complex.ofRealHom.comp (algebraMap ℤ ℝ)=algebraMap ℤ ℂ by ext; simp] at h
  have sep := polynomial_separation f g irr gn (by omega) (x:ℂ) rC
  rw [ev,Complex.norm_real,Real.norm_eq_abs] at sep
  have poly : F=(x-β)*((A:ℝ)*(x+β)+B) := by dsimp [F]; linear_combination hroot
  have lipschitz : |F| ≤ |x-β| *(3*H) := by
    rw [poly,abs_mul]; apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc
      _ ≤ |(A:ℝ)*(x+β)|+|(B:ℝ)| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul,abs_of_nonneg (add_nonneg hx.1.le hβ.1)]; nlinarith [bnd A (by simp),bnd B (by simp),mul_le_mul_of_nonneg_left (add_le_add hx.2.le hβ.2) (abs_nonneg (A:ℝ))]
  have fw : (1:ℝ) ≤ weight f := by exact_mod_cast (root_bound (by intro z; simp [z] at deg) root).1
  have ge : 1 ≤ (weight f:ℝ)^2*(3*H)^(f.natDegree-1)*(Q^2)⁻¹*(3*H) := by
    apply sep.trans
    rw [mul_assoc _ ((Q^2)⁻¹) _]
    gcongr
    exact lipschitz.trans (mul_le_mul_of_nonneg_right approx (by positivity))
  have e : (3*H)^(f.natDegree-1)*(3*H)=(3*H)^f.natDegree := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  change Q^2 ≤ _
  have le : Q^2 ≤ (weight f:ℝ)^2*(3*H)^f.natDegree := by
    apply (one_le_div (by positivity : 0<Q^2)).mp
    rw [← e,div_eq_mul_inv]; convert ge using 1 <;> ring
  convert le using 1 <;> dsimp [H] <;> ring

end BlockComplexity.CF
