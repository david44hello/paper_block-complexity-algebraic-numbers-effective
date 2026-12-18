/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import BlockComplexity.TraceBox
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
/-! # Primitive integral trace descent with the exact projective height bound -/
@[expose] public section
noncomputable section
namespace BlockComplexity
open NumberField Height Module Finset
universe u v
variable {K : Type u} [Field K] [NumberField K] {ι : Type v} [Fintype ι]

/-- A primitive integral normal annihilating the entire rational kernel of an
algebraic normal. The bound works over any number field, including non-Galois
fields. With absolute log height h it equals d exp(d h). -/
theorem trace_descent (y : ι → K) (hn : y≠0) :
    ∃ z : ι → ℤ, univ.gcd z=1 ∧ z≠0 ∧
      (∀ i, |(z i:ℝ)| ≤ finrank ℚ K * mulHeight y) ∧
      ∀ x : ι → ℚ, (∑ i, x i • y i)=0 → (∑ i, x i*(z i:ℚ))=0 := by
  classical
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  change y j≠0 at hj
  let v := (y j)⁻¹ • y
  have unit : v j=1 := by simp [v,hj,Pi.smul_apply]
  obtain ⟨m,hm,a,ha,sz⟩ := common_height_box v j unit
  have height : mulHeight v = mulHeight y := mulHeight_smul_eq_mulHeight y (inv_ne_zero hj)
  let c (i : ι) := Algebra.trace ℤ (𝓞 K) (a i)
  have nz : c j≠0 := by
    have cj : (c j:ℚ) = finrank ℚ K * (m:ℚ) := by
      dsimp only [c]; rw [Algebra.coe_trace_int,ha,unit,mul_one]
      simpa [nsmul_eq_mul] using (Algebra.trace_algebraMap (R := ℚ) (S := K) (m:ℚ))
    intro e; rw [e,Int.cast_zero] at cj
    exact (mul_ne_zero (by exact_mod_cast (finrank_pos (R := ℚ) (M := K)).ne') (by exact_mod_cast hm.ne')) cj.symm
  have bound (i : ι) : |(c i:ℝ)| ≤ finrank ℚ K*mulHeight y := by
    have e : (c i:ℂ) = ∑ σ : K →ₐ[ℚ] ℂ, σ (a i:K) := by
      dsimp only [c]; rw [← Rat.cast_intCast,Algebra.coe_trace_int]
      exact trace_eq_sum_embeddings (K := ℚ) (L := K) (x := (a i:K)) ℂ
    have b := norm_sum_le (univ : Finset (K →ₐ[ℚ] ℂ)) (fun σ => σ (a i:K))
    calc
      _ = ‖(c i:ℂ)‖ := by simp
      _ ≤ _ := e ▸ b
      _ ≤ ∑ _ : K →ₐ[ℚ] ℂ, mulHeight y := sum_le_sum (fun σ _ => by
        exact (InfinitePlace.le_iff_le (a i:K) (mulHeight y)).mp (height ▸ sz i) σ.toRingHom)
      _ = _ := by simp [AlgHom.card]
  obtain ⟨z,hz,primitive⟩ := extract_gcd c (univ_nonempty_iff.mpr ⟨j⟩)
  let g := univ.gcd c
  have fact (i : ι) : c i=g*z i := hz i (mem_univ i)
  have gn : g≠0 := by intro e; exact nz (by rw [fact,e,zero_mul])
  have g1 : (1:ℝ) ≤ |(g:ℝ)| := by exact_mod_cast Int.one_le_abs gn
  refine ⟨z,primitive,fun h => nz (by rw [fact,h]; simp),fun i => ?_,?_⟩
  · exact (le_mul_of_one_le_left (abs_nonneg _) g1).trans (by simpa only [fact i,Int.cast_mul,abs_mul] using bound i)
  · intro x orth
    have o : (∑ i, x i • (a i:K))=0 := by
      calc
        _ = (m:K)*(y j)⁻¹*(∑ i, x i • y i) := by
          rw [mul_sum]; apply sum_congr rfl; intro i _; rw [ha]; simp [v,Pi.smul_apply,Algebra.smul_def]; ring
        _ = _ := by rw [orth,mul_zero]
    have tr := congrArg (Algebra.trace ℚ K) o
    simp only [map_sum,map_smul,map_zero,← Algebra.coe_trace_int,smul_eq_mul] at tr
    apply mul_left_cancel₀ (a := (g:ℚ)) (by exact_mod_cast gn)
    rw [mul_zero,mul_sum]
    calc
      _ = ∑ i, x i*(c i:ℚ) := by apply sum_congr rfl; intro i _; rw [fact i,Int.cast_mul]; ring
      _ = _ := tr

end BlockComplexity
