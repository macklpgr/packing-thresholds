import RadixGraph
import ProjectionLower

noncomputable section
namespace Packing
open Finset Real MeasureTheory

lemma nearby_bins {x y W : ℝ} {n : ℕ} (h : 2^n * |x-y| ≤ W) :
    bin n x - bin n y ∈ Finset.Icc (-⌈W+1⌉) ⌈W+1⌉ := by
  rw [← abs_of_pos (by positivity : (0:ℝ) < 2^n), ← abs_mul] at h
  have hh : |(bin n x : ℝ) - bin n y| ≤ (⌈W+1⌉:ℝ) := by
    unfold bin
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp h).1, (abs_le.mp h).2, Int.le_ceil (W+1),
      Int.floor_le (2^n*x), Int.lt_floor_add_one (2^n*x),
      Int.floor_le (2^n*y), Int.lt_floor_add_one (2^n*y)]
  exact mem_Icc.mpr (abs_le.mp (by exact_mod_cast hh))

theorem RadixPath.projection_box (r : RadixPath) {T : Finset ℤ} {d b : ℝ}
    (he : r.Efficient T d) (hd : 0 ≤ d) (hb : d < b) {t : ℤ} (ht : t ∈ T)
    (c : ℝ) : BoxBound ((fun x => c * graphProj r.graph t x) '' Set.Ico 0 1) b := by
  obtain ⟨C, hc, hn⟩ := r.dyadic_count he hd hb ht
  let W := |c| * (1+|(t:ℝ)|)
  let J := Finset.Icc (-⌈W+1⌉) ⌈W+1⌉
  have hw : 0 ≤ W := by unfold W; positivity
  have hj : 0 < J.card := card_pos.mpr ⟨0, mem_Icc.mpr (by
    have hh : (0:ℤ) ≤ ⌈W+1⌉ := Int.ceil_nonneg (by positivity)
    omega)⟩
  refine ⟨C * J.card, by positivity, fun k => ?_⟩
  obtain ⟨n,hk,hn'⟩ := hn k
  obtain ⟨A,ha,hA⟩ := r.endpoint_cover t n
  let f := fun p : ℝ × ℤ => bin k (c*p.1) + p.2
  refine ⟨(A ×ˢ J).image f, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    let z := r.endpoint t n x
    refine mem_image.mpr ⟨(z, bin k (c*graphProj r.graph t x) - bin k (c*z)),
      mem_product.mpr ⟨hA x hx, nearby_bins ?_⟩, by simp [f]⟩
    rw [← mul_sub, abs_mul, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hk (abs_nonneg _)).trans
      ((le_div_iff₀ (r.scale_pos n)).mp (r.endpoint_error t n x))
  · have hu : ((A ×ˢ J).image f).card ≤ A.card * J.card :=
      card_image_le.trans (card_product ..).le
    calc
      _ ≤ (A.card:ℝ) * J.card := by exact_mod_cast hu
      _ ≤ C * exp (b * rate k) * J.card :=
        mul_le_mul_of_nonneg_right (ha.trans hn') (by positivity)
      _ = _ := by ring

theorem RadixPath.dim_le (r : RadixPath) {T : Finset ℤ} {d : ℝ}
    (he : r.Efficient T d) (hd : 0 ≤ d) {t : ℤ} (ht : t ∈ T)
    {E : Set ℝ} (hE : E ⊆ Set.Ico (0:ℝ) 1) {p : ℝ → ℝ} {c : ℝ}
    (hp : ∀ x ∈ E, p x = c * graphProj r.graph t x) :
    packDim (p '' E) ≤ d := by
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := exists_between h
  apply hb'.not_ge
  refine csInf_le ⟨0, fun _ hi => hi.1⟩ ⟨hd.trans hb.le,
    fun _ => (fun x => c * graphProj r.graph t x) '' Set.Ico 0 1, ?_,
    fun _ => r.projection_box he hd hb ht c⟩
  rintro _ ⟨x,hx,rfl⟩
  exact Set.mem_iUnion.mpr ⟨0,x,hE hx,(hp x hx).symm⟩

lemma exponent_nonneg (T : Finset ℝ) : 0 ≤ finiteExponent T := by
  obtain ⟨P, hp, _, _⟩ := line_cloud 0
  refine le_csInf ⟨_, P, by omega, rfl⟩ ?_
  rintro _ ⟨Q, _, rfl⟩
  exact div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)

theorem radix_attainment (T : Finset ℤ) (hne : T.Nonempty) :
    ∃ F : ℝ → ℝ, Measurable F ∧ ∀ E ⊆ Set.Ico (0:ℝ) 1, volume E ≠ 0 →
      (realSlopes T).sup' (hne.image _) (fun t => packDim (graphProj F t '' E)) =
        finiteExponent (realSlopes T) := by
  obtain ⟨r,hr⟩ := RadixPath.schedule T hne
  refine ⟨r.graph, r.graph_measurable, fun E hE hvol => le_antisymm
    (sup'_le _ _ ?_) (packing_projection_lower _ _ ?_ _ (hE.trans Set.Ico_subset_Icc_self) hvol)⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    exact r.dim_le hr (exponent_nonneg _) hs hE (c := 1) (fun _ _ => (one_mul _).symm)
  · intro t ht
    obtain ⟨s, _, rfl⟩ := mem_image.mp ht
    exact ⟨s, by simp⟩

#print axioms RadixPath.projection_box
#print axioms radix_attainment
end Packing
