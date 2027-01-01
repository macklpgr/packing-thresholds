import RadixSchedule

noncomputable section
namespace Packing.RadixPath
open Real Filter Finset

theorem weighted_schedule (T : Finset ℤ) (hne : T.Nonempty) (w : ℕ → ℝ)
    (hw : ∀ n, 0 < w n) (hs : Summable w) :
    ∃ r : RadixPath, Summable (fun n => (r.B n : ℝ) * w n) ∧
      r.Efficient T (finiteExponent (realSlopes T)) := by
  let d := finiteExponent (realSlopes T)
  have hd (j : ℕ) := full_digits T hne (ε := 1 / ((j:ℝ)+1)) (by positivity) 1
  choose B hB g hg using hd
  let u := fun n => √(∑' k, w (k+n))
  have he (n : ℕ) : u n ^ 2 = w n + u (n+1)^2 := by
    unfold u
    rw [sq_sqrt (tsum_nonneg (fun _ => (hw _).le)), sq_sqrt (tsum_nonneg (fun _ => (hw _).le))]
    rw [((summable_nat_add_iff n).mpr hs).tsum_eq_zero_add]
    simp only [zero_add, add_assoc, add_comm 1]
  have hu (n : ℕ) : 0 ≤ u n := sqrt_nonneg _
  have hlim : Tendsto u atTop (nhds 0) := by simpa [u] using (tendsto_sum_nat_add w).sqrt
  let P := fun n j : ℕ => B j ≤ n + B 0 ∧ (j = 0 ∨ (B j:ℝ) * u n ≤ 1)
  let idx := fun n => Nat.findGreatest (P n) n
  have hi (n : ℕ) : P n (idx n) :=
    Nat.findGreatest_spec (P := P n) (Nat.zero_le n) ⟨Nat.le_add_left _ _, Or.inl rfl⟩
  let r : RadixPath := ⟨fun n => B (idx n), fun n => g (idx n), fun _ => hB _,
    ⟨B 0,(hB 0).le,fun n => (hi n).1⟩, fun n => (hg (idx n)).2.1, fun n => (hg (idx n)).1⟩
  refine ⟨r, ?_, fun a ha => ?_⟩
  · have hu' (n : ℕ) : u (n+1) ≤ u n := by
      nlinarith [he n, hw n, hu (n+1), hu n]
    have hsum : Summable (fun n => u n - u (n+1)) := by
      apply summable_of_sum_range_le (c := u 0) (fun n => sub_nonneg.mpr (hu' n))
      intro N
      rw [sum_range_sub']
      exact sub_le_self _ (hu _)
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (Nat.cast_nonneg _) (hw n).le)
      _ ((hs.mul_left (B 0:ℝ)).add (hsum.mul_left 2))
    intro n
    change (B (idx n) : ℝ) * w n ≤ B 0 * w n + 2 * (u n - u (n+1))
    rcases (hi n).2 with hz|hz
    · rw [hz]
      linarith [hu' n]
    have hf : w n = (u n + u (n+1)) * (u n - u (n+1)) := by linarith [he n]
    have hk : (B (idx n):ℝ) * (u n + u (n+1)) ≤ 2 := by
      linarith [mul_le_mul_of_nonneg_left (hu' n) (Nat.cast_nonneg (α := ℝ) (B (idx n)))]
    apply le_add_of_nonneg_of_le (mul_nonneg (Nat.cast_nonneg _) (hw n).le)
    rw [hf, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr (hu' n))
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (sub_pos.mpr ha)
  have hl : ∀ᶠ n in atTop, (B j:ℝ) * u n ≤ 1 :=
    (hlim.const_mul (B j:ℝ)).eventually (ge_mem_nhds (by simp))
  filter_upwards [eventually_ge_atTop (max j (B j)),hl] with n hn h
  have hij : j ≤ idx n := Nat.le_findGreatest (P := P n) (by omega) ⟨by omega, Or.inr h⟩
  have hc : d + 1 / ((idx n:ℝ)+1) ≤ a := by
    have hh := one_div_le_one_div_of_le (by positivity : (0:ℝ) < j+1)
      (show (j:ℝ)+1 ≤ idx n+1 by exact_mod_cast Nat.succ_le_succ hij)
    unfold d
    linarith
  refine ⟨r.zero n, r.maps n, fun t ht => ?_⟩
  exact ((hg (idx n)).2.2 t ht).trans
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast (hB (idx n)).le) hc)
end Packing.RadixPath
