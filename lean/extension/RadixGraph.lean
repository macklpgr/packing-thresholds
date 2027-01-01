import RadixSchedule

/-! The mixed radix map before interpolation. -/

noncomputable section
namespace Packing.RadixPath
open Finset Real

variable (r : RadixPath)

def index (n : ℕ) (x : ℝ) := ⌊r.scale n * x⌋
def step (n : ℕ) (x : ℝ) := r.index (n+1) x - (r.B n : ℤ) * r.index n x

lemma step_mem (n : ℕ) (x : ℝ) : r.step n x ∈ alphabet (r.B n) := by
  have hb : (0:ℝ) < r.B n := by exact_mod_cast (Nat.zero_lt_one.trans (r.large n))
  unfold step index
  rw [scale, mul_assoc, alphabet, mem_Ico, sub_nonneg, Int.le_floor, sub_lt_iff_lt_add,
    Int.floor_lt]
  push_cast
  constructor
  · exact mul_le_mul_of_nonneg_left (Int.floor_le _) hb.le
  · linarith only [mul_lt_mul_of_pos_left (Int.lt_floor_add_one (r.scale n * x)) hb]

def height : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, x => height n x + (r.g n (r.step n x) : ℝ) / r.scale (n+1)

def graph (x : ℝ) := ⨆ n, r.height n x

lemma height_mono (x : ℝ) : Monotone (fun n => r.height n x) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := (mem_Ico.mp (r.maps n _ (r.step_mem n x))).1
  rw [height]
  exact le_add_of_nonneg_right (div_nonneg (by exact_mod_cast h) (r.scale_pos _).le)

lemma ceiling_anti (x : ℝ) : Antitone (fun n => r.height n x + 1/r.scale n) := by
  apply antitone_nat_of_succ_le
  intro n
  have h := (mem_Ico.mp (r.maps n _ (r.step_mem n x))).2
  have hb : (0:ℝ) < r.B n := by exact_mod_cast (Nat.zero_lt_one.trans (r.large n))
  have hs := r.scale_pos n
  rw [height, add_assoc, ← add_div, scale]
  apply add_le_add_right
  field_simp
  exact_mod_cast (show r.g n (r.step n x)+1 ≤ (r.B n : ℤ) by omega)

lemma tail (n : ℕ) (x : ℝ) : r.height n x ≤ r.graph x ∧
    r.graph x ≤ r.height n x + 1/r.scale n := by
  have hu (m : ℕ) : r.height m x ≤ r.height n x + 1/r.scale n := by
    rcases le_total m n with h|h
    · exact (r.height_mono x h).trans (le_add_of_nonneg_right (by
        exact div_nonneg zero_le_one (r.scale_pos _).le))
    · exact (le_add_of_nonneg_right (div_nonneg zero_le_one (r.scale_pos m).le)).trans
        (r.ceiling_anti x h)
  exact ⟨le_ciSup ⟨_, Set.forall_mem_range.mpr hu⟩ n, ciSup_le hu⟩

lemma graph_range (x : ℝ) : r.graph x ∈ Set.Icc (0:ℝ) 1 := by
  simpa [height,scale] using r.tail 0 x

lemma graph_measurable : Measurable r.graph := by
  apply Measurable.iSup
  intro n
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hi (m : ℕ) : Measurable (r.index m) :=
      (measurable_id.const_mul (r.scale m)).floor
    have ht : Measurable (r.step n) :=
      (hi (n+1)).sub ((measurable_of_countable (fun j : ℤ => (r.B n:ℤ) * j)).comp (hi n))
    exact ih.add (((measurable_of_countable (fun i => (r.g n i : ℝ))).comp ht).div_const _)

def endpoint (t : ℤ) (n : ℕ) (x : ℝ) :=
  r.height n x + (t:ℝ) * (r.index n x / r.scale n)

lemma endpoint_step (t : ℤ) (n : ℕ) (x : ℝ) :
    r.endpoint t (n+1) x = r.endpoint t n x +
      ((r.g n (r.step n x) + t * r.step n x : ℤ) : ℝ) / r.scale (n+1) := by
  have hs := r.scale_pos n
  have hb : (0:ℝ) < r.B n := by exact_mod_cast (Nat.zero_lt_one.trans (r.large n))
  unfold endpoint
  rw [height, scale]
  unfold step
  push_cast
  field_simp
  ring

lemma endpoint_cover (t : ℤ) (n : ℕ) :
    ∃ A : Finset ℝ, (A.card : ℝ) ≤ r.count t n ∧
      ∀ x ∈ Set.Ico (0:ℝ) 1, r.endpoint t n x ∈ A := by
  induction n with
  | zero =>
    refine ⟨{0}, by simp [count], fun x hx => ?_⟩
    have h : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr (by simpa using hx)
    simp [endpoint, height, index, scale, h]
  | succ n ih =>
    obtain ⟨A, ha, hA⟩ := ih
    let J := (alphabet (r.B n)).image fun i => r.g n i + t*i
    let f := fun p : ℝ × ℤ => p.1 + p.2 / r.scale (n+1)
    refine ⟨(A ×ˢ J).image f, ?_, fun x hx => ?_⟩
    · have h : ((A ×ˢ J).image f).card ≤ A.card * J.card :=
        card_image_le.trans (card_product ..).le
      exact (show (((A ×ˢ J).image f).card : ℝ) ≤ (A.card:ℝ)*J.card by exact_mod_cast h).trans
        (mul_le_mul_of_nonneg_right ha (by positivity))
    · rw [endpoint_step]
      exact mem_image.mpr ⟨(r.endpoint t n x, r.g n (r.step n x) + t*r.step n x),
        mem_product.mpr ⟨hA x hx, mem_image.mpr ⟨_, r.step_mem n x, rfl⟩⟩, rfl⟩

lemma endpoint_error (t : ℤ) (n : ℕ) (x : ℝ) :
    |graphProj r.graph t x - r.endpoint t n x| ≤ (1+|(t:ℝ)|) / r.scale n := by
  have hs := r.scale_pos n
  have hx : |x - (r.index n x:ℝ)/r.scale n| ≤ 1/r.scale n := by
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hs).mpr (by
      rw [mul_comm]; exact Int.floor_le _))), sub_le_iff_le_add, ← add_div, le_div_iff₀ hs]
    rw [mul_comm, add_comm]
    exact (Int.lt_floor_add_one _).le
  obtain ⟨h₁,h₂⟩ := r.tail n x
  rw [show graphProj r.graph t x - r.endpoint t n x =
    (r.graph x - r.height n x) + t * (x - (r.index n x:ℝ)/r.scale n) by
      unfold graphProj endpoint; ring]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h₁), add_div]
  exact add_le_add (by linarith) ((mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans
    (by rw [← mul_div_assoc, mul_one]))

end Packing.RadixPath
