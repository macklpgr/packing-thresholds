import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Dyadic prefixes, cellwise integration and cancellation under uniform input. -/

noncomputable section
open Set MeasureTheory Finset
namespace Packing

def D (n : ℕ) (x : ℝ) : ℕ := ⌊2 ^ n * x⌋₊
def pt (n j : ℕ) : ℝ := j / (2 : ℝ) ^ n

lemma parent (n : ℕ) (x : ℝ) : D (n+1) x / 2 = D n x := by
  unfold D
  rw [show (2:ℝ)^(n+1) * x = 2^n * x * (↑(2:ℕ) : ℝ) by push_cast; ring]
  exact Nat.mul_cast_floor_div_cancel (by decide) _

lemma pt_width (n j : ℕ) : pt n (j+1) - pt n j = 1 / 2^n := by
  unfold pt
  push_cast
  ring

lemma pt_mono (n j : ℕ) : pt n j ≤ pt n (j+1) := by
  apply sub_nonneg.mp
  rw [pt_width]
  positivity

lemma bin_pt (n j : ℕ) : D n (pt n j) = j := by
  unfold D pt
  rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0)]
  simp

lemma bin_inside {n j : ℕ} {x : ℝ} (hx : x ∈ Ioo (pt n j) (pt n (j+1))) :
    D n x = j := by
  have a := (div_lt_iff₀ (by positivity : (0:ℝ) < 2^n)).mp hx.1
  have b := (lt_div_iff₀ (by positivity : (0:ℝ) < 2^n)).mp hx.2
  push_cast at b
  unfold D
  rw [mul_comm]
  exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) a.le)).mpr ⟨a.le, b⟩

lemma in_cell {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    0 ≤ pt n (D n x) ∧ pt n (D n x) ≤ x ∧
    x ≤ pt n (D n x + 1) ∧ pt n (D n x + 1) ≤ 1 := by
  have hp : (0:ℝ) < 2^n := by positivity
  have ht := mul_pos hp hx.1
  have hb : D n x < 2^n := (Nat.floor_lt ht.le).mpr (by
    push_cast
    exact mul_lt_of_lt_one_right hp hx.2)
  unfold pt
  refine ⟨by positivity, (div_le_iff₀ hp).mpr ?_, (le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_⟩
  · rw [mul_comm]; exact Nat.floor_le ht.le
  · rw [mul_comm]; push_cast; exact (Nat.lt_floor_add_one _).le
  · rw [one_mul]; exact_mod_cast Nat.succ_le_of_lt hb

/-- A real random variable determined by the first n binary digits. -/
def Prefix (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, D n x = D n y → f x = f y

variable {n m : ℕ} {f g : ℝ → ℝ}

lemma Prefix.later (h : Prefix n f) (hn : n ≤ m) : Prefix m f := by
  induction hn with
  | refl => exact h
  | @step k _ ih =>
    intro x y he
    apply ih
    rw [← parent k x, ← parent k y, he]

lemma Prefix.map (h : Prefix n f) (p : ℝ → ℝ) : Prefix n (fun x => p (f x)) :=
  fun _ _ e => congrArg p (h e)

lemma Prefix.pair (hf : Prefix n f) (hg : Prefix n g) (p : ℝ → ℝ → ℝ) :
    Prefix n (fun x => p (f x) (g x)) :=
  fun _ _ e => congrArg₂ p (hf e) (hg e)

abbrev Integrable01 (f : ℝ → ℝ) := IntervalIntegrable f volume 0 1
def avg (f : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, f x

lemma cell_integrable (h : ∀ j : ℕ, ∃ g : ℝ → ℝ, Continuous g ∧
    EqOn f g (Ioo (pt n j) (pt n (j+1)))) : Integrable01 f := by
  have hi : ∀ j < 2^n, IntervalIntegrable f volume (pt n j) (pt n (j+1)) := by
    intro j _
    obtain ⟨g, hg, he⟩ := h j
    apply (hg.intervalIntegrable _ _).congr_uIoo
    rw [uIoo_of_le (pt_mono n j)]
    exact he.symm
  simpa [pt] using IntervalIntegrable.trans_iterate (a := pt n) hi

lemma Prefix.onCell (hf : Prefix n f) (j : ℕ) :
    EqOn f (fun _ => f (pt n j)) (Ioo (pt n j) (pt n (j+1))) :=
  fun _ hx => hf ((bin_inside hx).trans (bin_pt n j).symm)

lemma Prefix.integrable (hf : Prefix n f) : Integrable01 f :=
  cell_integrable (n := n) fun j => ⟨_, continuous_const, hf.onCell j⟩

lemma Prefix.average (hf : Prefix n f) :
    avg f = ∑ j ∈ range (2^n), (1 / 2^n) * f (pt n j) := by
  have hi : ∀ j < 2^n, IntervalIntegrable f volume (pt n j) (pt n (j+1)) := by
    intro j _
    apply (continuous_const (y := f (pt n j)) |>.intervalIntegrable _ _).congr_uIoo
    rw [uIoo_of_le (pt_mono n j)]
    exact (hf.onCell j).symm
  have eq := intervalIntegral.sum_integral_adjacent_intervals (a := pt n) hi
  have a : pt n 0 = 0 := by simp [pt]
  have b : pt n (2^n) = 1 := by simp [pt]
  rw [a, b] at eq
  unfold avg
  rw [← eq]
  apply sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_congr_Ioo_of_le (pt_mono n j) (hf.onCell j),
    intervalIntegral.integral_const, pt_width, smul_eq_mul]

lemma avg_add (hf : Integrable01 f) (hg : Integrable01 g) :
    avg (fun x => f x + g x) = avg f + avg g := intervalIntegral.integral_add hf hg

lemma avg_sub (hf : Integrable01 f) (hg : Integrable01 g) :
    avg (fun x => f x - g x) = avg f - avg g := intervalIntegral.integral_sub hf hg

lemma avg_mul (c : ℝ) (f : ℝ → ℝ) : avg (fun x => c * f x) = c * avg f :=
  intervalIntegral.integral_const_mul c f

lemma avg_const (c : ℝ) : avg (fun _ => c) = c := by simp [avg]

lemma avg_le (hf : Integrable01 f) (hg : Integrable01 g)
    (h : ∀ x ∈ Ioo (0:ℝ) 1, f x ≤ g x) : avg f ≤ avg g :=
  intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hf hg h

end Packing
