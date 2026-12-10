/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic
import Mathlib.Tactic
/-! # Regular continued-fraction cylinders and palindromic prefixes -/
@[expose] public section
noncomputable section
namespace BlockComplexity
namespace CF
open Matrix
def step (a : ℕ+) : Matrix (Fin 2) (Fin 2) ℤ := !![0,1;1,(a:ℕ)]
def wordMatrix (w : List ℕ+) := (w.map step).prod
def value : List ℕ+ → ℝ → ℝ
  | [],t => t
  | a::w,t => ((a:ℝ)+value w t)⁻¹

theorem matrix_append (u v : List ℕ+) : wordMatrix (u++v)=wordMatrix u*wordMatrix v := by simp [wordMatrix]
theorem matrix_reverse (w : List ℕ+) : wordMatrix w.reverse=(wordMatrix w).transpose := by
  induction w with
  | nil => simp [wordMatrix]
  | cons a w ih =>
    rw [List.reverse_cons,matrix_append,ih]; simp only [wordMatrix,List.map_cons,List.prod_cons,Matrix.transpose_mul]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [step]

theorem det_word (w : List ℕ+) : (wordMatrix w).det=(-1:ℤ)^w.length := by
  induction w with
  | nil => simp [wordMatrix]
  | cons a w ih =>
    change (step a*wordMatrix w).det=_
    rw [det_mul,ih,List.length_cons,pow_succ']; congr 1; simp [step,det_fin_two]

private theorem entries (w : List ℕ+) : (∀ i j, 0≤wordMatrix w i j) ∧ 0<wordMatrix w 1 1 := by
  induction w with
  | nil => constructor
           · intro i j; fin_cases i <;> fin_cases j <;> decide
           · decide
  | cons a w ih =>
    change (∀ i j, 0≤(step a*wordMatrix w) i j) ∧ 0<(step a*wordMatrix w) 1 1
    constructor
    · intro i j; rw [Matrix.mul_apply]; apply Finset.sum_nonneg; intro k _; apply mul_nonneg _ (ih.1 _ _)
      fin_cases i <;> fin_cases k <;> simp [step]
    · simp [Matrix.mul_apply,Fin.sum_univ_two,step]
      exact add_pos_of_nonneg_of_pos (ih.1 _ _) (mul_pos (by exact_mod_cast a.property) ih.2)

theorem value_mem (w : List ℕ+) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : value w t ∈ Set.Icc (0:ℝ) 1 := by
  induction w with
  | nil => exact ht
  | cons a w ih =>
    have a1 : (1:ℝ)≤a := by exact_mod_cast a.property
    have pos : 1 ≤ (a:ℝ)+value w t := by linarith [ih.1]
    exact ⟨inv_nonneg.mpr (by linarith),inv_le_one_of_one_le₀ pos⟩

theorem value_append (u v : List ℕ+) (t : ℝ) : value (u++v) t=value u (value v t) := by
  induction u with | nil => rfl | cons a u ih => simp [value,ih]

theorem linear_fraction (w : List ℕ+) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    let M := wordMatrix w
    value w t = ((M 0 0:ℝ)*t+M 0 1)/((M 1 0:ℝ)*t+M 1 1) := by
  induction w with
  | nil => simp [wordMatrix,value,Matrix.one_apply]
  | cons a w ih =>
    have e := entries w
    let M := wordMatrix w
    have nn (i j : Fin 2) : (0:ℝ)≤M i j := by exact_mod_cast e.1 i j
    have pos : (0:ℝ)<M 1 1 := by exact_mod_cast e.2
    have h : 0≤t := ht.1
    have c0 := nn 1 0
    have ap : (0:ℝ)<a := by exact_mod_cast a.property
    have den : 0<(M 1 0:ℝ)*t+M 1 1 := by positivity
    change ((a:ℝ)+value w t)⁻¹ = (((step a*M) 0 0:ℝ)*t+(step a*M) 0 1)/(((step a*M) 1 0:ℝ)*t+(step a*M) 1 1)
    rw [ih]
    simp [step,Matrix.mul_apply,Fin.sum_univ_two]
    change ((a:ℝ)+((M 0 0:ℝ)*t+M 0 1)/((M 1 0:ℝ)*t+M 1 1))⁻¹ = _
    rw [add_div' _ _ _ den.ne',inv_div]
    congr 1 <;> ring

theorem cylinder_distance (w : List ℕ+) {t u : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (hu : u∈Set.Icc (0:ℝ) 1) :
    let M := wordMatrix w
    |value w t-value w u|=|t-u|/(((M 1 0:ℝ)*t+M 1 1)*((M 1 0:ℝ)*u+M 1 1)) := by
  let M := wordMatrix w
  have cp : (0:ℝ)≤M 1 0 := by exact_mod_cast (entries w).1 1 0
  have dp : (0:ℝ)<M 1 1 := by exact_mod_cast (entries w).2
  have den {v : ℝ} (hv : 0≤v) : 0 < (M 1 0:ℝ)*v+M 1 1 := by positivity
  have e : value w t-value w u = (((M.det:ℤ):ℝ)*(t-u))/(((M 1 0:ℝ)*t+M 1 1)*((M 1 0:ℝ)*u+M 1 1)) := by
    rw [linear_fraction w ht,linear_fraction w hu]
    change _ / ((M 1 0:ℝ)*t+M 1 1) - _ / ((M 1 0:ℝ)*u+M 1 1) = _
    rw [div_sub_div _ _ (den ht.1).ne' (den hu.1).ne',Matrix.det_fin_two]; push_cast
    congr 1; dsimp [M]; ring
  dsimp only; rw [e,abs_div,abs_mul,abs_of_pos (mul_pos (den ht.1) (den hu.1))]
  simp [M,det_word,abs_pow]

theorem cylinder_diameter (w : List ℕ+) {t u : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (hu : u∈Set.Icc (0:ℝ) 1) :
    |value w t-value w u| ≤ ((wordMatrix w 1 1:ℝ)^2)⁻¹ := by
  rw [cylinder_distance w ht hu]
  have cp : (0:ℝ)≤wordMatrix w 1 0 := by exact_mod_cast (entries w).1 1 0
  have dp : (0:ℝ)<wordMatrix w 1 1 := by exact_mod_cast (entries w).2
  have dt := mul_nonneg cp ht.1
  have du := mul_nonneg cp hu.1
  rw [← one_div]; apply div_le_div₀ (by norm_num)
  · exact abs_sub_le_iff.mpr ⟨by linarith [ht.2,hu.1],by linarith [hu.2,ht.1]⟩
  · positivity
  · rw [pow_two]; gcongr <;> linarith

/-- For a palindromic prefix the off-diagonal continuants coincide and the
same denominator approximates x and x² simultaneously. -/
theorem palindrome_simultaneous (w : List ℕ+) (pal : w.reverse=w) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    let M := wordMatrix w
    let x := value w t
    M 1 0=M 0 1 ∧ |M 0 0*M 1 1-(M 0 1)^2|=1 ∧ 0<M 1 1 ∧
      |(M 1 1:ℝ)*x-M 0 1| ≤ (M 1 1:ℝ)⁻¹ ∧ |(M 1 1:ℝ)*x^2-M 0 0| ≤ 3/(M 1 1:ℝ) := by
  let M := wordMatrix w
  let x := value w t
  have sym := matrix_reverse w
  rw [pal] at sym
  have off : M 1 0=M 0 1 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℤ => m 1 0) sym
  have det : |M 0 0*M 1 1-(M 0 1)^2|=1 := by
    have h := congrArg abs (det_word w)
    simpa [← show M=wordMatrix w from rfl,det_fin_two,off,pow_two,abs_pow] using h
  have dp : (0:ℝ)<M 1 1 := by exact_mod_cast (entries w).2
  have bp : (0:ℝ)≤M 0 1 := by exact_mod_cast (entries w).1 0 1
  have zero : value w 0=(M 0 1:ℝ)/M 1 1 := by simpa using linear_fraction w (t := 0) (by simp)
  have bq : (M 0 1:ℝ)≤M 1 1 := (div_le_one dp).mp (zero ▸ (value_mem w (t := 0) (by simp)).2)
  have xx := value_mem w ht
  have xdom : 0≤x ∧ x≤1 := xx
  have approx := cylinder_diameter w ht (u := 0) (by simp)
  rw [zero] at approx
  have err : |(M 1 1:ℝ)*x-M 0 1| ≤ (M 1 1:ℝ)⁻¹ := calc
    _ = (M 1 1:ℝ)*|x-(M 0 1:ℝ)/M 1 1| := by rw [← abs_of_pos dp,← abs_mul] <;> simp only [abs_of_pos dp,mul_sub,mul_div_cancel₀,dp.ne',mul_div_cancel_left₀] <;> congr 1 <;> field_simp [dp.ne'] <;> ring
    _ ≤ (M 1 1:ℝ)*((M 1 1:ℝ)^2)⁻¹ := mul_le_mul_of_nonneg_left approx dp.le
    _ = _ := by field_simp
  refine ⟨off,det,(entries w).2,err,?_⟩
  apply (le_div_iff₀ dp).mpr
  have bounded : |(M 1 1:ℝ)*x+M 0 1| ≤ 2*(M 1 1:ℝ) := by
    rw [abs_of_nonneg (add_nonneg (mul_nonneg dp.le xdom.1) bp)]
    linarith [mul_le_of_le_one_right dp.le xdom.2]
  have rem : |((M 1 1:ℝ)*x-M 0 1)*((M 1 1:ℝ)*x+M 0 1)| ≤ 2 := by
    rw [abs_mul]; apply (mul_le_mul err bounded (abs_nonneg _) (inv_nonneg.mpr dp.le)).trans_eq
    field_simp
  have detR : |(M 0 0:ℝ)*M 1 1-(M 0 1:ℝ)^2|=1 := by exact_mod_cast det
  change |(M 1 1:ℝ)*x^2-M 0 0| *_ ≤ _
  conv_lhs => rhs; rw [← abs_of_pos dp]
  rw [← abs_mul]
  calc
    _ = |((M 1 1:ℝ)*x-M 0 1)*((M 1 1:ℝ)*x+M 0 1)-((M 0 0:ℝ)*M 1 1-(M 0 1:ℝ)^2)| := by congr 1; ring
    _ ≤ |((M 1 1:ℝ)*x-M 0 1)*((M 1 1:ℝ)*x+M 0 1)| + |(M 0 0:ℝ)*M 1 1-(M 0 1:ℝ)^2| := by
      have triangle (a b : ℝ) : |a-b| ≤ |a|+|b| := by
        rw [sub_eq_add_neg]; exact (abs_add_le a (-b)).trans_eq (by rw [abs_neg])
      exact triangle _ _
    _ ≤ _ := by linarith

end CF
end BlockComplexity
