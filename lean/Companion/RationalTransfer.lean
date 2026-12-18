/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Companion.Subspace
public import BlockComplexity.TraceDescent
import Mathlib.Tactic
/-! # UNREFEREED Subspace input with verified primitive rational descent -/
@[expose] public section
noncomputable section
namespace BlockCompanion
open NumberField Module Height
variable {K : Type} [Field K] [NumberField K] {r count : ℕ}

/-- Apply the announced theorem to a rational tuple embedded into K and
descend its output, preserving the explicit rational height bound. -/
theorem rational_subspace_transfer (input : AnnouncedEffectiveSubspace) (D : LocalFrames K r count)
    (ν : ℕ) (hr : 2≤r) (x : Fin r → ℚ) (nz : x≠0)
    (small : D.defect (fun i => algebraMap ℚ K (x i)) ≤ Real.exp (-(r+1/((ν:ℝ)+1))*
      finrank ℚ K*projectiveLog (fun i => algebraMap ℚ K (x i))))
    (large : (threshold r count (finrank ℚ K) ν:ℝ)*
      (1+D.rowBound+Real.log |(NumberField.discr K:ℝ)|+D.primeCost) <
      projectiveLog (fun i => algebraMap ℚ K (x i))) :
    ∃ z : Fin r → ℤ, Finset.univ.gcd z=1 ∧ z≠0 ∧ (∑ i, x i*(z i:ℚ))=0 ∧
      ∀ i, |(z i:ℝ)| ≤ finrank ℚ K *
        Real.exp ((finrank ℚ K:ℝ)*((4:ℝ)^r*((r:ℝ)+1)^2*(1+D.rowBound))) := by
  have nonzero : (fun i => algebraMap ℚ K (x i)) ≠ 0 := by
    intro h; exact nz (funext fun i => (algebraMap ℚ K).injective (by simpa using congrFun h i))
  obtain ⟨y,hy,orth,bound⟩ := input K r count ν hr D _ nonzero small large
  obtain ⟨z,gcd,hn,size,rel⟩ := BlockComplexity.trace_descent y hy
  have lg : projectiveLog y=Real.log (mulHeight y)/finrank ℚ K := by rw [NumberField.mulHeight_eq hy]; rfl
  rw [lg,div_le_iff₀ (show (0:ℝ)<finrank ℚ K by exact_mod_cast (finrank_pos (R := ℚ) (M := K)))] at bound
  have h := (Real.log_le_iff_le_exp (mulHeight_pos y)).mp bound
  refine ⟨z,gcd,hn,rel x (by simpa [Algebra.smul_def,mul_comm] using orth),fun i => (size i).trans ?_⟩
  rw [mul_comm _ ((4:ℝ)^r*((r:ℝ)+1)^2*(1+D.rowBound))]
  exact mul_le_mul_of_nonneg_left h (by positivity)
end BlockCompanion
