/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import BlockComplexity.Continuants
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
/-! # A quadratic algebraic approximant to a general continued-fraction stammer -/
@[expose] public section
noncomputable section
namespace BlockComplexity.CF
open Matrix
private theorem nonneg_entry (w : List ℕ+) (i j : Fin 2) : 0≤wordMatrix w i j := by
  induction w generalizing i j with
  | nil => fin_cases i <;> fin_cases j <;> decide
  | cons a w ih =>
    change 0≤(step a*wordMatrix w) i j; rw [Matrix.mul_apply]
    apply Finset.sum_nonneg; intro k _; apply mul_nonneg _ (ih k j)
    fin_cases i <;> fin_cases k <;> simp [step]

theorem qpos (w : List ℕ+) : 0<wordMatrix w 1 1 := by
  induction w with
  | nil => decide
  | cons a w ih =>
    change 0<(step a*wordMatrix w) 1 1
    simp [step,Matrix.mul_apply,Fin.sum_univ_two]
    exact add_pos_of_nonneg_of_pos (nonneg_entry ..) (mul_pos (by exact_mod_cast a.property) ih)

private theorem entry_le (w : List ℕ+) (i j : Fin 2) : wordMatrix w i j ≤ wordMatrix w 1 1 := by
  have cd (v : List ℕ+) : wordMatrix v 1 0 ≤ wordMatrix v 1 1 := by
    induction v using List.reverseRecOn with
    | nil => decide
    | append_singleton v a _ =>
      rw [matrix_append]; simp [wordMatrix,step,Matrix.mul_apply,Fin.sum_univ_two]
      have h := nonneg_entry v 1 0
      have d := qpos v
      change wordMatrix v 1 1 ≤ wordMatrix v 1 0 + wordMatrix v 1 1*(a.val:ℤ)
      exact (le_mul_of_one_le_right d.le (by exact_mod_cast a.property)).trans (le_add_of_nonneg_left h)
  have bd (v : List ℕ+) : wordMatrix v 0 1 ≤ wordMatrix v 1 1 := by simpa [matrix_reverse] using cd v.reverse
  fin_cases i <;> fin_cases j
  · cases w with
    | nil => decide
    | cons a w =>
      have one : wordMatrix (a::w) 0 0=wordMatrix w 1 0 := by change (step a*wordMatrix w) 0 0=_; simp [step,Matrix.mul_apply,Fin.sum_univ_two]
      have two : wordMatrix (a::w) 0 1=wordMatrix w 1 1 := by change (step a*wordMatrix w) 0 1=_; simp [step,Matrix.mul_apply,Fin.sum_univ_two]
      exact one ▸ ((cd w).trans (two ▸ bd (a::w)))
  · exact bd _
  · exact cd _
  · rfl

private theorem fixed_point (w : List ℕ+) : ∃ z ∈ Set.Icc (0:ℝ) 1, value w z=z := by
  have con : ContinuousOn (value w) (Set.Icc (0:ℝ) 1) := by
    induction w with
    | nil => exact continuousOn_id
    | cons a w ih =>
      apply (continuousOn_const.add ih).inv₀
      intro t ht
      exact (add_pos_of_pos_of_nonneg (by exact_mod_cast a.property : (0:ℝ)<a) (value_mem w ht).1).ne'
  obtain ⟨z,hz,eq⟩ := intermediate_value_Icc' (zero_le_one : (0:ℝ)≤1) (con.sub continuousOn_id)
    (show (0:ℝ)∈Set.Icc (value w 1-1) (value w 0-0) from ⟨by linarith [(value_mem w (t := 1) (by simp)).2],by simpa using (value_mem w (t := 0) (by simp)).1⟩)
  exact ⟨z,hz,sub_eq_zero.mp eq⟩

private theorem mobius_relation (w : List ℕ+) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    let M := wordMatrix w
    (value w t*(M 1 0:ℝ)-M 0 0)*t+(value w t*(M 1 1:ℝ)-M 0 1)=0 := by
  have dp : (0:ℝ)<wordMatrix w 1 1 := by exact_mod_cast qpos w
  have cp : (0:ℝ)≤wordMatrix w 1 0 := by exact_mod_cast nonneg_entry w 1 0
  have den := add_pos_of_nonneg_of_pos (mul_nonneg cp ht.1) dp
  have e := (eq_div_iff den.ne').mp (linear_fraction w ht)
  dsimp only; linear_combination e

/-- If v is a prefix of finitely many copies of the nonempty period u, the
prefix wuv shares its entire cylinder with a root of a nonzero integral
quadratic of explicitly bounded coefficient size. The tail t can be any
number in [0,1]. -/
theorem periodic_quadratic_prefix (w u v : List ℕ+) (hu : u≠[])
    (repeatPrefix : ∃ k rem, v++rem = (List.replicate k u).flatten) {t : ℝ}
    (ht : t∈Set.Icc (0:ℝ) 1) :
    ∃ β ∈ Set.Icc (0:ℝ) 1, ∃ A B C : ℤ, (A≠0 ∨ B≠0 ∨ C≠0) ∧
      (A:ℝ)*β^2+B*β+C=0 ∧
      (∀ c ∈ ({A,B,C}:Finset ℤ), |c| ≤ 4*wordMatrix w 1 1*wordMatrix (w++u) 1 1) ∧
      |value (w++u++v) t-β| ≤ ((wordMatrix (w++u++v) 1 1:ℝ)^2)⁻¹ := by
  classical
  let M := wordMatrix w
  let N := wordMatrix (w++u)
  let A := M 1 0*N 1 1 - N 1 0*M 1 1
  let B := N 1 0*M 0 1+M 1 1*N 0 0-M 1 0*N 0 1-N 1 1*M 0 0
  let C := M 0 0*N 0 1-N 0 0*M 0 1
  let E (x : ℝ) := (A:ℝ)*x^2+B*x+C
  have poly (x : ℝ) : E x =
      (x*M 1 0-M 0 0)*(x*N 1 1-N 0 1)-(x*N 1 0-N 0 0)*(x*M 1 1-M 0 1) := by
    dsimp [E,A,B,C]; push_cast; ring
  obtain ⟨θ,hθ,fixed⟩ := fixed_point u
  let β := value w θ
  have e : value (w++u) θ=β := by rw [value_append,fixed]
  have eq1 := mobius_relation w hθ
  have eq2 := mobius_relation (w++u) hθ
  rw [e] at eq2
  have root : E β=0 := by
    rw [poly]; dsimp only at eq1 eq2
    linear_combination (β*(M 1 0)-M 0 0)*eq2 - (β*(N 1 0)-N 0 0)*eq1
  have nontriv : A≠0 ∨ B≠0 ∨ C≠0 := by
    by_contra! zero
    let x := value w 0
    have h1 : x*M 1 1-M 0 1=0 := by simpa [x,M] using mobius_relation w (t := 0) (by simp)
    have h0 : x*M 1 0-M 0 0 ≠ 0 := by
      intro h
      have det : (M 0 0:ℝ)*M 1 1-(M 0 1:ℝ)*M 1 0=0 := by linear_combination (M 1 0:ℝ)*h1-(M 1 1:ℝ)*h
      have d : M.det=0 := by rw [det_fin_two]; exact_mod_cast det
      exact (pow_ne_zero w.length (by decide : (-1:ℤ)≠0)) ((det_word w).symm.trans d)
    have h2 : x*N 1 1-N 0 1≠0 := by
      intro h
      have p : 0<value u 0 := by
        cases u with
        | nil => contradiction
        | cons a u =>
          exact inv_pos.mpr (add_pos_of_pos_of_nonneg (by exact_mod_cast a.property : (0:ℝ)<a) (value_mem u (t := 0) (by simp)).1)
      have same : value (w++u) 0=x := by
        rw [linear_fraction (w++u) (t := 0) (by simp)]
        simp only [mul_zero,zero_add]
        exact (div_eq_iff (by exact_mod_cast (qpos (w++u)).ne' : (N 1 1:ℝ)≠0)).mpr (sub_eq_zero.mp h).symm
      rw [value_append] at same
      have dist := cylinder_distance w (value_mem u (t := 0) (by simp)) (u := 0) (by simp)
      have dp : (0:ℝ)<M 1 1 := by exact_mod_cast qpos w
      dsimp only at dist; rw [same,sub_self,abs_zero] at dist
      have cp : (0:ℝ)≤M 1 0 := by exact_mod_cast nonneg_entry w 1 0
      change 0=|value u 0-0|/(((M 1 0:ℝ)*value u 0+M 1 1)*((M 1 0:ℝ)*0+M 1 1)) at dist
      simp only [sub_zero,abs_of_pos p,mul_zero,zero_add] at dist
      exact (div_pos p (by positivity)).ne' dist.symm
    have v0 : E x=0 := by simp [E,zero.1,zero.2.1,zero.2.2]
    rw [poly,h1,mul_zero,sub_zero] at v0
    exact (mul_ne_zero h0 h2) v0
  have bound (i j k l : Fin 2) : |M i j*N k l| ≤ M 1 1*N 1 1 := by
    rw [abs_of_nonneg (mul_nonneg (nonneg_entry ..) (nonneg_entry ..))]
    exact mul_le_mul (entry_le ..) (entry_le ..) (nonneg_entry ..) (nonneg_entry ..)
  refine ⟨β,value_mem w hθ,A,B,C,nontriv,root,?_,?_⟩
  · intro c hc
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl
    all_goals dsimp only [A,B,C]; rw [abs_le]
    all_goals have h i j k l := abs_le.mp (bound i j k l)
    all_goals constructor <;> nlinarith [h 1 0 1 1,h 1 1 1 0,h 0 1 1 0,h 1 1 0 0,h 1 0 0 1,h 0 0 1 1,h 0 0 0 1,h 0 1 0 0]
  · obtain ⟨k,rem,hk⟩ := repeatPrefix
    have per (k : ℕ) : value (List.replicate k u).flatten θ=θ := by
      induction k with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ,List.flatten_cons,value_append,ih,fixed]
    have same : value (w++u++v) (value rem θ)=β := by
      rw [value_append,← value_append v rem,hk,per,e]
    rw [← same]; exact cylinder_diameter _ ht (value_mem rem hθ)

end BlockComplexity.CF
