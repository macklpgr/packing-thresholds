import Martingale

/-! Dyadic linear interpolation and its normalized error, pointwise. -/

noncomputable section
open Set MeasureTheory
namespace Packing

def L (F : ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  F (pt n (D n x)) + (x - pt n (D n x)) * S F n x

def err (F : ℝ → ℝ) (n : ℕ) (x : ℝ) := 2^n * (F x - L F n x)

/-- A is the slope cap at just the terminal scale, C Φ(M) in (1). -/
def Modulus (F : ℝ → ℝ) (M : ℕ) (A : ℝ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |x-y| ≤ 1 / 2^M →
    2^M * |F x - F y| ≤ A

variable {F : ℝ → ℝ} {M n : ℕ} {x A : ℝ}

lemma L_right (F : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    L F n x = F (pt n (D n x + 1)) + (x - pt n (D n x + 1)) * S F n x := by
  have h : (pt n (D n x + 1) - pt n (D n x)) * S F n x =
      F (pt n (D n x + 1)) - F (pt n (D n x)) := by
    rw [pt_width, S, slope]
    field_simp
  unfold L
  linarith only [h]

private lemma scaled_dist {a b : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hw : b - a = 1 / 2^n) : 0 ≤ 2^n * (x-a) ∧ 2^n * (x-a) ≤ 1 := by
  have hp : (0:ℝ) < 2^n := by positivity
  refine ⟨mul_nonneg hp.le (sub_nonneg.mpr ha), ?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ hp).mp (by linarith)

lemma interpolation_step (F : ℝ → ℝ) (n : ℕ) (hx : x ∈ Ioo (0:ℝ) 1) :
    2^(n+1) * |L F (n+1) x - L F n x| ≤ |S F (n+1) x - S F n x| := by
  obtain ⟨_, ha, hb, _⟩ := in_cell hx (n+1)
  have hc := parent n x
  have cases : D (n+1) x = 2 * D n x ∨ D (n+1) x = 2 * D n x + 1 := by omega
  rcases cases with he | ho
  · have eq : pt (n+1) (D (n+1) x) = pt n (D n x) := by rw [he, pt_even]
    have h := (scaled_dist ha hb (pt_width _ _)).2
    rw [show L F (n+1) x - L F n x = (x - pt (n+1) (D (n+1) x)) *
        (S F (n+1) x - S F n x) by unfold L; rw [eq]; ring,
        abs_mul, abs_of_nonneg (sub_nonneg.mpr ha), ← mul_assoc]
    exact mul_le_of_le_one_left (abs_nonneg _) h
  · have eq : pt (n+1) (D (n+1) x + 1) = pt n (D n x + 1) := by rw [ho, pt_right]
    have h := (scaled_dist (x := pt (n+1) (D (n+1) x + 1) - x)
      (a := 0) (b := 1 / 2^(n+1)) (sub_nonneg.mpr hb)
      (by linarith [pt_width (n+1) (D (n+1) x)]) (sub_zero _)).2
    rw [sub_zero] at h
    rw [show L F (n+1) x - L F n x = (x - pt (n+1) (D (n+1) x+1)) *
        (S F (n+1) x - S F n x) by rw [L_right, L_right F n, eq]; ring,
        abs_mul, abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr hb), ← mul_assoc]
    exact mul_le_of_le_one_left (abs_nonneg _) h

lemma err_step (F : ℝ → ℝ) (n : ℕ) (hx : x ∈ Ioo (0:ℝ) 1) :
    2 * err F n x ^ 2 ≤ err F (n+1) x ^ 2 + (S F (n+1) x - S F n x)^2 := by
  have h := interpolation_step F n hx
  rw [← abs_of_pos (by positivity : 0 < (2:ℝ)^(n+1)), ← abs_mul,
    show (2:ℝ)^(n+1) * (L F (n+1) x - L F n x) =
      2 * err F n x - err F (n+1) x by unfold err; ring] at h
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, sq_abs] at hh
  linarith only [hh, sq_nonneg (err F n x - err F (n+1) x)]

lemma Modulus.slope_bound (h : Modulus F M A) (hx : x ∈ Ioo (0:ℝ) 1) :
    |S F M x| ≤ A := by
  obtain ⟨ha, hl, hr, hb⟩ := in_cell hx M
  rw [S, slope, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^M)]
  exact h _ ⟨hx.1.le.trans hr, hb⟩ _ ⟨ha, hl.trans hx.2.le⟩
    (by rw [abs_of_nonneg (sub_nonneg.mpr (hl.trans hr)), pt_width])

lemma Modulus.error_bound (h : Modulus F M A) (hx : x ∈ Ioo (0:ℝ) 1) :
    |err F M x| ≤ A := by
  obtain ⟨ha, hl, hr, hb⟩ := in_cell hx M
  let a := pt M (D M x)
  let b := pt M (D M x + 1)
  let z := 2^M * (x-a)
  have hz : 0 ≤ z ∧ z ≤ 1 := scaled_dist hl hr (pt_width _ _)
  have hw : b-a = 1 / 2^M := pt_width _ _
  have l := h x ⟨hx.1.le, hx.2.le⟩ a ⟨ha, hl.trans hx.2.le⟩
    (by rw [abs_of_nonneg (sub_nonneg.mpr hl), ← hw]; exact sub_le_sub_right hr _)
  have r := h x ⟨hx.1.le, hx.2.le⟩ b ⟨hx.1.le.trans hr, hb⟩
    (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr), ← hw]; exact sub_le_sub_left hl _)
  have eq : err F M x = (1-z) * (2^M * (F x - F a)) + z * (2^M * (F x - F b)) := by
    unfold err L S slope z a b
    ring
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul z, abs_of_nonneg (sub_nonneg.mpr hz.2), abs_of_nonneg hz.1,
    abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^M)]
  linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hz.2),
    mul_le_mul_of_nonneg_left r hz.1]

lemma error_integrable (hF : ContinuousOn F (Icc 0 1)) (n : ℕ) :
    Integrable01 (fun x => err F n x ^ 2) := by
  have hi : ∀ j < 2^n, IntervalIntegrable (fun x => err F n x ^ 2)
      volume (pt n j) (pt n (j+1)) := by
    intro j hj
    have hsub : Icc (pt n j) (pt n (j+1)) ⊆ Icc (0:ℝ) 1 := by
      apply Icc_subset_Icc (by unfold pt; positivity)
      apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr
      rw [one_mul]; exact_mod_cast Nat.succ_le_of_lt hj
    have hc : ContinuousOn (fun x => (2^n * (F x -
        (F (pt n j) + (x - pt n j) * slope F n j))) ^ 2)
        (Icc (pt n j) (pt n (j+1))) :=
      (continuousOn_const.mul ((hF.mono hsub).sub (continuousOn_const.add
        ((continuousOn_id.sub continuousOn_const).mul continuousOn_const)))).pow 2
    apply (hc.intervalIntegrable_of_Icc (pt_mono n j)).congr_uIoo
    rw [uIoo_of_le (pt_mono n j)]
    intro x hx
    simp only [err, L, S, bin_inside hx]
  simpa [pt] using IntervalIntegrable.trans_iterate (a := pt n) hi

end Packing
