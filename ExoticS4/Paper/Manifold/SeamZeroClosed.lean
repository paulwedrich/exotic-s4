import ExoticS4.Paper.Manifold.BarZeroThreeCollars
import ExoticS4.Paper.Manifold.CoreWinding

/-!
# Closed normal truncations at seam zero

In the two bundle blocks a truncated collar is described by the two sheets
of the exchanged-hole coordinate. Only the positive sheet meets the filling
(X l.514–523, 610–623).
-/

noncomputable section

open Set Topology

namespace ExoticS4.KnotBar

open BarPantsCollar

private abbrev E := seamZeroFilledChartIn seamZeroNormalDisk le_rfl
private abbrev trunc (R : ℝ) := seamZeroBarCollar '' {p : Domain | p.2.2 ≤ R}

private def bound (R : ℝ) (s : ℂ) : ℝ :=
  seamZeroTaperRadius (‖s - 1‖ ^ 2) (fiberSeamRadius (-s) R)

private theorem pants_neg {s : ℂ} (h₀ : s ≠ 0) (hn : s ≠ -1) : -s ∈ PantsShear.pants :=
  ⟨neg_ne_zero.mpr h₀, fun h ↦ hn (neg_eq_iff_eq_neg.mp h)⟩

private theorem bound_lt {s : ℂ} (hs : -s ∈ PantsShear.pants) (R : ℝ) : bound R s < 3 :=
  (seamZeroTaperRadius_bounds (sq_nonneg _) (fiberSeamRadius_pos hs R)
    (lt_trans (fiberSeamRadius_lt_bound hs R) (by linarith [pantsTaper_lt_one (-s)]))).2

private theorem bound_cont {X : Type*} [TopologicalSpace X] {s : X → ℂ}
    (hs : Continuous s) (h : ∀ x, -s x ∈ PantsShear.pants) (R : ℝ) :
    Continuous (fun x ↦ bound R (s x)) := by
  have ha := ((hs.sub continuous_const).norm.pow 2 : Continuous (fun x ↦ ‖s x - 1‖ ^ 2))
  have hk : Continuous (fun x ↦ fiberSeamRadius (-s x) R) :=
    (continuous_const (y := (1 / 16 : ℝ) * unitSigmoid R)).mul (contDiff_pantsTaper.continuous.comp hs.neg)
  exact hk.add (((continuous_const (y := (2 : ℝ))).mul hk).div (ha.add hk)
    (fun x ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (fiberSeamRadius_pos (h x) R)).ne'))

private theorem mem_chart (p : Domain) : seamZeroBarCollar p ∈ E.source := by
  have hp := (seamZeroBarCollar_source ▸ mem_univ p : p ∈ seamZeroBarCollar.source)
  exact E.map_target hp.2

private theorem coord_image (R : ℝ) (d s : ℂ) (he : (d,s) ∈ E.target) :
    E.symm (d,s) ∈ trunc R ↔ ‖d‖ ≤ bound R s := by
  have h := he
  rw [seamZeroFilledChartIn_target] at h
  have hs := pants_neg h.2.1 h.2.2.1
  have hd : 0 < ‖d‖ := h.1.1
  have hk := fiberSeamRadius_pos hs R
  let a := ‖s - 1‖ ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  have hm := seamZeroTaperRadius_strictMonoOn ha
  constructor
  · rintro ⟨p,hp,heq⟩
    have hc := (seamZeroBarCollar_coordinates p).symm.trans
      ((congrArg E heq).trans (E.right_inv he))
    have hz : -(p.2.1 : ℂ) = s := congrArg Prod.snd hc
    have hz' : (p.2.1 : ℂ) = -s := by simpa only [neg_neg] using congrArg Neg.neg hz
    have hn := congrArg (fun q : ℂ × ℂ ↦ ‖q.1‖) hc
    have ht := fiberSeamRadius_pos hs p.2.2
    have hpos := (seamZeroTaperRadius_bounds ha ht
      ((fiberSeamRadius_lt_bound hs _).trans (by linarith [pantsTaper_lt_one (-s)]))).1
    change ‖(seamZeroTaperRadius (‖-(p.2.1 : ℂ) - 1‖ ^ 2)
      (fiberSeamRadius p.2.1 p.2.2) : ℂ) * (p.1 : ℂ)‖ = ‖d‖ at hn
    rw [hz, hz', norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hpos.le] at hn
    rw [← hn]
    apply hm.monotoneOn ht hk
    change (1 / 16 : ℝ) * unitSigmoid p.2.2 * pantsTaper (-s) ≤ 1 / 16 * unitSigmoid R * pantsTaper (-s)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (unitSigmoid_strictMono.monotone hp) (by norm_num)) (pantsTaper_nonneg _)
  · intro hb
    let r := seamZeroUntaperRadius a ‖d‖
    obtain ⟨hr, hT⟩ := seamZeroTaperRadius_untaper ha hd (fun h₀ ↦ h.2.2.2 (by
      have hh : ‖s - 1‖ = 0 := by nlinarith
      exact sub_eq_zero.mp (norm_eq_zero.mp hh)))
    change 0 < r at hr
    change seamZeroTaperRadius a r = ‖d‖ at hT
    have hle : r ≤ fiberSeamRadius (-s) R := by
      apply (hm.le_iff_le hr hk).mp
      exact hT.le.trans hb
    let t := 16 * r / pantsTaper (-s)
    have htp := pantsTaper_pos hs
    have ht : 0 < t := div_pos (by linarith) htp
    have htR : t ≤ unitSigmoid R := by
      rw [div_le_iff₀ htp]
      unfold fiberSeamRadius at hle
      linarith
    have ht1 := htR.trans_lt (unitSigmoid_lt_one R)
    let p : Domain := (PantsShear.circlePhase d (norm_pos_iff.mp hd), (⟨-s,hs⟩,unitLogit t))
    refine ⟨p, unitSigmoid_strictMono.le_iff_le.mp (by
      change unitSigmoid (unitLogit t) ≤ _
      rwa [unitSigmoid_unitLogit ht ht1]), ?_⟩
    apply E.injOn (mem_chart p) (E.map_target he)
    rw [E.right_inv he, seamZeroBarCollar_coordinates]
    have hrad : fiberSeamRadius (-s) (unitLogit t) = r := by
      unfold fiberSeamRadius
      rw [unitSigmoid_unitLogit ht ht1]
      dsimp [t]
      field_simp [htp.ne']
    change ((seamZeroTaperRadius (‖-(-s) - 1‖ ^ 2) (fiberSeamRadius (-s) (unitLogit t)) : ℂ) *
      PantsShear.phase d, -(-s)) = (d,s)
    rw [neg_neg, hrad, hT]
    rw [PantsShear.phase, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd.ne')]

private structure Slit where
  base : Set ℂ
  avoids : base ⊆ {w | w ≠ 0 ∧ w ≠ 1}
  root : ℂ → ℂ
  sqr : ∀ w ∈ base, root w ^ 2 = w
  smooth : ContinuousOn root base
  pt : ℂ × ℂ → BundleSpace
  inj : InjOn pt (puncturesᶜ ×ˢ base)
  proj : ∀ {f w}, f ∉ punctures → w ∈ base → (pt (f,w)).proj = w
  chart : ∀ q : ℂ × ℂ, q.1 ∈ exchangedDisk → q.2 ^ 2 ∈ base →
    seamZeroBundleChart.symm q = pt (exchangedCoordinatesInv root q)

private def slitA : Slit where
  base := baseA
  avoids := fun w hw ↦ (Set.ext_iff.mp baseA_union_baseB w).mp (.inl hw)
  root := Complex.sqrt
  sqr := fun w _ ↦ halfTurnRoot_sq w
  smooth := fun _ h ↦ (contDiffAt_halfTurnRoot (baseA_mem_halfTurnSlit h)).continuousAt.continuousWithinAt
  pt := ptA
  inj := by
    intro x hx y hy he
    rw [ptA_of_mem hx, ptA_of_mem hy] at he
    exact congrArg Subtype.val (OpenGlue.inl_injective he)
  proj := by intro f w hf hw; rw [ptA_of_mem ⟨hf,hw⟩]; rfl
  chart := seamZeroBundleChart_symm_baseA

private def slitB : Slit where
  base := baseB
  avoids := fun w hw ↦ (Set.ext_iff.mp baseA_union_baseB w).mp (.inr hw)
  root := seamZeroRootB
  sqr := seamZeroRootB_sq
  smooth := continuousOn_seamZeroRootB
  pt := ptB
  inj := by
    intro x hx y hy he
    rw [ptB_of_mem hx, ptB_of_mem hy] at he
    exact congrArg Subtype.val (OpenGlue.inr_injective he)
  proj := by intro f w hf hw; rw [ptB_of_mem ⟨hf,hw⟩]; rfl
  chart := seamZeroBundleChart_symm_baseB

private theorem roots_avoid {s w : ℂ} (h : s ^ 2 = w) (hw : w ≠ 0 ∧ w ≠ 1) :
    s ≠ 0 ∧ s ≠ 1 ∧ s ≠ -1 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals rintro rfl; norm_num at h; simp_all

private theorem Slit.read (B : Slit) {d s : ℂ} (hd : d ∈ seamZeroNormalDisk) (hw : s ^ 2 ∈ B.base) :
    let f := s / B.root (s ^ 2) * (1 + seamZeroRadius s * d)
    f ∉ punctures ∧ E.symm (d,s) = bundleInclusion (B.pt (f,s ^ 2)) := by
  obtain ⟨h₀,h₁,hn⟩ := roots_avoid (s := s) rfl (B.avoids hw)
  let q := seamZeroOldCoordinates (d,s)
  have ha := seamZeroOld_mem_disk_of_normalDisk (q := (d,s)) hd h₁
  have he : exchangedCoordinatesInv B.root q =
      (s / B.root (s ^ 2) * (1 + seamZeroRadius s * d), s ^ 2) := by
    change (s / B.root (s ^ 2) * Complex.sqrt (1 + q.1), s ^ 2) = _
    rw [seamZeroOld_sqrt_of_normalDisk (q := (d,s)) hd]
  refine ⟨?_, ?_⟩
  · apply exchangedFiber_notMem
    have hh := exchangedCoordinatesInv_fiber_sq B.root q (B.avoids hw).1 (B.sqr _ hw)
    rw [he] at hh
    change _ ^ 2 - 1 ∈ exchangedDisk
    rwa [hh, add_sub_cancel_left]
  · rw [seamZeroFilledChartIn_symm_bundle le_rfl _ hd h₀ h₁ hn, seamZeroChart_symm_apply,
      B.chart q ha hw, he]
    rfl

private theorem filledBase_coord {d s : ℂ} (he : (d,s) ∈ E.target) :
    filledBase (E.symm (d,s)) = s ^ 2 := by
  rw [seamZeroFilledChartIn_target] at he
  by_cases hs : s = 1
  · subst s
    obtain ⟨y,hy,hy'⟩ := seamZeroFilledChartIn_symm_core le_rfl d he.1 (he.2.2.2 rfl)
    rw [hy']
    change 1 + (y : ℂ × ℂ).1 = 1 ^ 2
    rw [hy]; norm_num
  have hw : s ^ 2 ≠ 0 ∧ s ^ 2 ≠ 1 := ⟨pow_ne_zero _ he.2.1, by
    intro hh
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp (hh.trans (one_pow 2).symm) with h | h
    · exact hs h
    · exact he.2.2.1 h⟩
  have aux (B : Slit) (hb : s ^ 2 ∈ B.base) : filledBase (E.symm (d,s)) = s ^ 2 := by
    obtain ⟨hf,hq⟩ := B.read he.1 hb
    rw [hq, filledBase_bundle, B.proj hf hb]
  rcases (Set.ext_iff.mp baseA_union_baseB _).mpr hw with h | h
  · exact aux slitA h
  · exact aux slitB h

private theorem trunc_iff (R : ℝ) (x : OSpace) :
    x ∈ trunc R ↔ ∃ d s : ℂ, (d,s) ∈ E.target ∧ E.symm (d,s) = x ∧ ‖d‖ ≤ bound R s := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    let q := E (seamZeroBarCollar p)
    have hq : q ∈ E.target := E.map_source (mem_chart p)
    have he := E.left_inv (mem_chart p)
    exact ⟨q.1,q.2,hq,he,(coord_image _ _ _ hq).mp (he.symm ▸ ⟨p,hp,rfl⟩)⟩
  · rintro ⟨d,s,hq,rfl,hb⟩
    exact (coord_image _ _ _ hq).mpr hb

private def sheet (R : ℝ) (s f : ℂ) : Prop :=
  ‖(f - 1) / seamZeroRadius s‖ ≤ bound R s

private theorem native_mem (B : Slit) (R : ℝ) {f w : ℂ} (hf : f ∉ punctures) (hw : w ∈ B.base) :
    bundleInclusion (B.pt (f,w)) ∈ trunc R ↔
      sheet R (B.root w) f ∨ sheet R (-B.root w) (-f) := by
  let r := B.root w
  have hr : r ^ 2 = w := B.sqr w hw
  have hw' := B.avoids hw
  have hr₀ := (roots_avoid hr hw').1
  have hbase : filledBase (bundleInclusion (B.pt (f,w))) = w := (filledBase_bundle _).trans (B.proj hf hw)
  rw [trunc_iff]
  constructor
  · rintro ⟨d,s,hq,he,hb⟩
    have hs : s ^ 2 = w := (filledBase_coord hq).symm.trans ((congrArg filledBase he).trans hbase)
    have htarget := hq
    rw [seamZeroFilledChartIn_target] at htarget
    obtain ⟨hn,hh⟩ := B.read htarget.1 (hs ▸ hw)
    change _ = bundleInclusion _ at hh
    have hinj : Function.Injective bundleInclusion := fun _ _ h ↦ OpenGlue.inl_injective h
    have he' := B.inj ⟨hn,hs ▸ hw⟩ ⟨hf,hw⟩ (hinj (hh.symm.trans he))
    have hF := congrArg Prod.fst he'
    change s / B.root (s ^ 2) * (1 + seamZeroRadius s * d) = f at hF
    rw [hs] at hF
    change s / r * _ = f at hF
    have hρ := seamZeroRadius_ne_zero (roots_avoid hs hw').2.1
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp (hs.trans hr.symm) with h | h
    · left
      change ‖(f - 1) / seamZeroRadius r‖ ≤ bound R r
      rw [← h]
      rw [h, div_self hr₀, one_mul, ← h] at hF
      rw [← hF, add_sub_cancel_left, mul_div_cancel_left₀ _ hρ]
      exact hb
    · right
      change ‖(-f - 1) / seamZeroRadius (-r)‖ ≤ bound R (-r)
      rw [← h]
      rw [h, neg_div, div_self hr₀, neg_one_mul, ← h] at hF
      rw [← hF, neg_neg, add_sub_cancel_left, mul_div_cancel_left₀ _ hρ]
      exact hb
  · have aux {s v : ℂ} (hs : s ^ 2 = w) (hv : v ≠ 1)
        (hfv : s / r * v = f) (h : sheet R s v) :
        ∃ d s : ℂ, (d,s) ∈ E.target ∧ E.symm (d,s) = bundleInclusion (B.pt (f,w)) ∧ ‖d‖ ≤ bound R s := by
      obtain ⟨h₀,h₁,hn⟩ := roots_avoid hs hw'
      let d := (v-1) / seamZeroRadius s
      have hρ := seamZeroRadius_ne_zero h₁
      have hd : d ∈ seamZeroNormalDisk :=
        ⟨norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr hv) hρ),
          (show ‖d‖ ≤ bound R s from h).trans_lt ((bound_lt (pants_neg h₀ hn) R).trans (by norm_num))⟩
      have hq : (d,s) ∈ E.target := by
        rw [seamZeroFilledChartIn_target]
        exact ⟨hd,h₀,hn,fun he ↦ (h₁ he).elim⟩
      refine ⟨d,s,hq,?_,h⟩
      rw [(B.read hd (hs ▸ hw)).2]
      rw [hs]
      have hd' : seamZeroRadius s * d = v - 1 := mul_div_cancel₀ _ hρ
      rw [hd', add_sub_cancel, hfv]
    rintro (h | h)
    · apply aux hr (fun e ↦ hf (by simp [e,punctures])) _ h
      rw [div_self hr₀, one_mul]
    · apply aux (by simpa only [neg_sq] using hr : (-r) ^ 2 = w)
        (fun e ↦ hf (by simp [show f = -1 from neg_eq_iff_eq_neg.mp e,punctures])) _ h
      rw [neg_div, div_self hr₀, neg_one_mul, neg_neg]

private theorem native_closed (B : Slit) (R : ℝ) :
    IsClosed {x : ↥(puncturesᶜ ×ˢ B.base) | bundleInclusion (B.pt x.val) ∈ trunc R} := by
  let r := fun x : ↥(puncturesᶜ ×ˢ B.base) ↦ B.root x.val.2
  have hr : Continuous r := B.smooth.comp_continuous (continuous_snd.comp continuous_subtypeVal) (fun x ↦ x.property.2)
  have f : Continuous (fun x : ↥(puncturesᶜ ×ˢ B.base) ↦ x.val.1) := continuous_fst.comp continuous_subtypeVal
  have aux {s v : ↥(puncturesᶜ ×ˢ B.base) → ℂ} (hs : Continuous s) (hv : Continuous v)
      (hsq : ∀ x, s x ^ 2 = x.val.2) : IsClosed {x | sheet R (s x) (v x)} := by
    have h x := roots_avoid (hsq x) (B.avoids x.property.2)
    exact isClosed_le (((hv.sub continuous_const).div (contDiff_seamZeroRadius.continuous.comp hs)
      (fun x ↦ seamZeroRadius_ne_zero (h x).2.1)).norm)
      (bound_cont hs (fun x ↦ pants_neg (h x).1 (h x).2.2) R)
  have hp := aux hr f (fun x ↦ B.sqr _ x.property.2)
  have hn := aux hr.neg f.neg (fun x ↦ (neg_sq _).trans (B.sqr _ x.property.2))
  convert hp.union hn using 1
  ext x
  exact native_mem B R x.property.1 x.property.2

private theorem fill_native (y : fillBlock) (hα : (y : ℂ × ℂ).1 ≠ 0) :
    ∃ B : Slit, (fillInv y).2 ∈ B.base ∧ B.root (fillInv y).2 = Complex.sqrt (fillInv y).2 ∧
      bundleInclusion (B.pt (fillInv y)) = OpenGlue.inr fillGlue y := by
  have hc := fillInv_mem_C y hα
  have hf := fillInv_notMem_punctures y hα
  have hU := fillInv_mem_seamSevenRegion y hα
  rcases (Set.ext_iff.mp baseA_union_baseB _).mpr (baseEndAnnulus_one_avoids hc) with h | h
  · refine ⟨slitA,h,rfl,?_⟩
    rw [← seamSevenProductChart_symm_fillInv y hα]
    change bundleInclusion (ptA (fillInv y)) = bundleInclusion ((stationaryRegionChart seamSevenRegion seamSevenRegion_fixed).symm (fillInv y))
    rw [stationaryRegionChart_symm_of_mem_baseA seamSevenRegion seamSevenRegion_fixed _ hf h hU, ptA_of_mem ⟨hf,h⟩]
  · refine ⟨slitB,h,seamZeroRootB_right (baseEndAnnulus_one_re hc),?_⟩
    rw [← seamSevenProductChart_symm_fillInv y hα]
    change bundleInclusion (ptB (fillInv y)) = bundleInclusion ((stationaryRegionChart seamSevenRegion seamSevenRegion_fixed).symm (fillInv y))
    rw [stationaryRegionChart_symm_of_mem_baseB seamSevenRegion seamSevenRegion_fixed _ hf h hU, ptB_of_mem ⟨hf,h⟩]

private theorem fill_off_core (R : ℝ) (y : fillBlock) (hα : (y : ℂ × ℂ).1 ≠ 0) :
    OpenGlue.inr fillGlue y ∈ trunc R ↔
      ‖(seamZeroFillParameters y).1‖ ≤ bound R (seamZeroFillParameters y).2 := by
  obtain ⟨B,hb,hr,he⟩ := fill_native y hα
  let f := (fillInv y).1
  let w := (fillInv y).2
  let s := Complex.sqrt w
  have hs : s ^ 2 = w := halfTurnRoot_sq _
  have hwn := B.avoids hb
  have h₁ := (roots_avoid hs hwn).2.1
  have hneg := roots_avoid (s := -s) ((neg_sq s).trans hs) hwn
  have hnear : ‖f - 1‖ < 1 / 8 := (fillInv_near_q y hα).1
  have hbad : ¬ sheet R (-s) (-f) := by
    intro hh
    have hu := (show ‖(-f - 1) / seamZeroRadius (-s)‖ ≤ bound R (-s) from hh).trans_lt
      (bound_lt (pants_neg hneg.1 hneg.2.2) R)
    rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr (seamZeroRadius_ne_zero hneg.2.1))] at hu
    have htri := norm_add_le (-f - 1) (f - 1)
    rw [show -f - 1 + (f - 1) = -(2 : ℂ) by ring, norm_neg] at htri
    norm_num at htri
    linarith [norm_seamZeroRadius_lt (-s)]
  refine ((congrArg (fun x : OSpace ↦ x ∈ trunc R) he.symm).to_iff.trans (native_mem B R (fillInv_notMem_punctures y hα) hb)).trans ?_
  change sheet R (B.root w) f ∨ sheet R (-B.root w) (-f) ↔ _
  change B.root w = s at hr
  rw [hr]
  rw [or_iff_left hbad]
  have hαs : (y : ℂ × ℂ).1 = s ^ 2 - 1 := by rw [hs]; change _ = (1 + _) - 1; ring
  have hcoord : (f - 1) / seamZeroRadius s = (y : ℂ × ℂ).2 * seamZeroCornerScale s := by
    change ((1 + (y : ℂ × ℂ).1 ^ 2 * (y : ℂ × ℂ).2) - 1) / _ = _
    rw [hαs, seamZeroRadius, seamZeroCornerScale]
    field_simp [sub_ne_zero.mpr h₁, seamZeroScale_ne_zero s]
    ring
  exact show ‖(f - 1) / seamZeroRadius s‖ ≤ bound R s ↔ _ by rw [hcoord]; rfl

private theorem fill_core (R : ℝ) (y : fillBlock) (hα : (y : ℂ × ℂ).1 = 0) :
    OpenGlue.inr fillGlue y ∈ trunc R ↔
      ‖(seamZeroFillParameters y).1‖ ≤ bound R (seamZeroFillParameters y).2 := by
  let d := 4 * (y : ℂ × ℂ).2
  have hcoord : seamZeroFillParameters y = (d,1) := by
    have hs : Complex.sqrt (1 : ℂ) = 1 := by simpa only [one_pow] using slit_sqrt_sq_of_re_pos (s := 1) (by norm_num)
    norm_num [seamZeroFillParameters, hα, d, seamZeroCornerScale, seamZeroScale, hs, mul_comm]
  rw [hcoord]
  have hd : 2 < ‖d‖ := by
    rw [show ‖d‖ = 4 * ‖(y : ℂ × ℂ).2‖ by simp [d]]
    linarith [y.property.2.1]
  have same {z : ℂ} (hz : z ∈ seamZeroNormalDisk) (h₂ : 2 < ‖z‖) :
      E.symm (z,1) = OpenGlue.inr fillGlue y ↔ z = d := by
    obtain ⟨v,hv,hv'⟩ := seamZeroFilledChartIn_symm_core le_rfl z hz h₂
    rw [hv']
    constructor
    · intro he
      have hh := congrArg (fun t : fillBlock ↦ (t : ℂ × ℂ).2) (OpenGlue.inr_injective he)
      change (v : ℂ × ℂ).2 = _ at hh
      rw [hv] at hh
      change z / 4 = _ at hh
      dsimp [d]; linear_combination 4 * hh
    · rintro rfl
      apply congrArg (OpenGlue.inr fillGlue)
      apply Subtype.ext
      rw [hv]
      apply Prod.ext hα.symm
      change _ / 4 = _
      dsimp [d]
      ring
  refine (trunc_iff R _).trans ?_
  constructor
  · rintro ⟨z,s,he,heq,hb⟩
    have hs := (filledBase_coord he).symm.trans (congrArg filledBase heq)
    change s ^ 2 = 1 + (y : ℂ × ℂ).1 at hs
    rw [hα, add_zero] at hs
    rw [seamZeroFilledChartIn_target] at he
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp (hs.trans (one_pow 2).symm) with rfl | hn
    · rwa [← (same he.1 (he.2.2.2 rfl)).mp heq]
    · exact (he.2.2.1 hn).elim
  · intro hb
    have hP : -(1 : ℂ) ∈ PantsShear.pants := pants_neg one_ne_zero (by norm_num)
    have hN : d ∈ seamZeroNormalDisk := ⟨by linarith, hb.trans_lt ((bound_lt hP R).trans (by norm_num))⟩
    refine ⟨d,1,?_,(same hN hd).mpr rfl,hb⟩
    rw [seamZeroFilledChartIn_target]
    exact ⟨hN,one_ne_zero,by norm_num,fun _ ↦ hd⟩

/-- Bounded inward normal truncations of the actual seam-zero collar are closed
in the corner-filled core (X l.514–523, 610–623). -/
theorem seamZeroBarCollar_closed_trunc (R : ℝ) :
    IsClosed (seamZeroBarCollar '' {p : Domain | p.2.2 ≤ R}) := by
  change IsClosed (trunc R)
  apply (OpenGlue.isQuotientMap_mk (e := fillGlue)).isClosed_preimage.mp
  apply isClosed_sum_iff.mpr
  constructor
  · apply (OpenGlue.isQuotientMap_mk (e := bundleGlue)).isClosed_preimage.mp
    apply isClosed_sum_iff.mpr
    constructor
    · have hA : IsClosed {x : blockA | bundleInclusion (ptA x) ∈ trunc R} := native_closed slitA R
      convert hA using 1
      ext x
      change bundleInclusion (OpenGlue.inl bundleGlue x) ∈ trunc R ↔ bundleInclusion (ptA x) ∈ trunc R
      rw [ptA_of_mem x.property]
    · have hB : IsClosed {x : blockB | bundleInclusion (ptB x) ∈ trunc R} := native_closed slitB R
      convert hB using 1
      ext x
      change bundleInclusion (OpenGlue.inr bundleGlue x) ∈ trunc R ↔ bundleInclusion (ptB x) ∈ trunc R
      rw [ptB_of_mem x.property]
  · have hc : Continuous (fun x : fillBlock ↦ seamZeroFillParameters x) :=
      contDiffOn_seamZeroFillParameters.continuousOn.comp_continuous continuous_subtypeVal Subtype.property
    have hp (x : fillBlock) : -(seamZeroFillParameters x).2 ∈ PantsShear.pants := by
      let s := Complex.sqrt (1 + (x : ℂ × ℂ).1)
      have hslit := Complex.mem_slitPlane_of_norm_lt_one (x.property.1.trans (by norm_num : (1 / 4 : ℝ) < 1))
      have hpos : 0 < s.re := (Complex.sqrt_re_pos_iff _).mpr hslit
      apply pants_neg (s := s)
      · intro hh; rw [hh] at hpos; norm_num at hpos
      · intro hh; rw [hh] at hpos; norm_num at hpos
    have he := isClosed_le (continuous_fst.comp hc).norm (bound_cont (continuous_snd.comp hc) hp R)
    convert he using 1
    ext x
    by_cases h : (x : ℂ × ℂ).1 = 0
    · exact fill_core R x h
    · exact fill_off_core R x h

/-- Far out in the base, a seam-zero point has a native fiber within inverse
base modulus of one of the two exchanged punctures (X l.500–519). -/
theorem seamZeroBarCollar_outer_sheet (p : Domain) (hr : 256 < ‖filledBase (seamZeroBarCollar p)‖) :
    let x := seamZeroBarCollar p
    let w := filledBase x
    ∃ f e : ℂ, (e = 1 ∨ e = -1) ∧ f ∉ punctures ∧ ‖f - e‖ * ‖w‖ ≤ 1 ∧
      ((w ∈ baseA ∧ x = bundleInclusion (ptA (f, w))) ∨
       (w ∈ baseB ∧ x = bundleInclusion (ptB (f, w)))) := by
  let x := seamZeroBarCollar p
  let q := E x
  let s := q.2
  let d := q.1
  let u := fiberSeamRadius p.2.1 p.2.2
  have hx := mem_chart p
  have hq : q ∈ E.target := E.map_source hx
  have hinv : E.symm q = x := E.left_inv hx
  have hw : filledBase x = s ^ 2 := hinv ▸ filledBase_coord hq
  have hc := seamZeroBarCollar_coordinates p
  have hs : s = -(p.2.1 : ℂ) := congrArg Prod.snd hc
  have hsn : ‖s‖ ^ 2 = ‖filledBase x‖ := by rw [hw, norm_pow]
  have hbig : 16 < ‖s‖ := by nlinarith [show 256 < ‖filledBase x‖ from hr, sq_nonneg (‖s‖ + 16), norm_nonneg s]
  have ha : 2 ≤ ‖s - 1‖ ^ 2 := by
    have hl := norm_sub_norm_le s 1
    rw [norm_one] at hl
    nlinarith [sq_nonneg (‖s - 1‖ - 15)]
  have hu : 0 < u := fiberSeamRadius_pos p.2.1.property _
  have hT := (seamZeroTaperRadius_bounds (sq_nonneg (‖s - 1‖)) hu
    ((fiberSeamRadius_lt_bound p.2.1.property _).trans (by linarith [pantsTaper_lt_one p.2.1.val]))).1
  have hdn : ‖d‖ = seamZeroTaperRadius (‖s - 1‖ ^ 2) u := by
    have h := congrArg (fun z : ℂ × ℂ ↦ ‖z.1‖) hc
    change ‖d‖ = ‖(seamZeroTaperRadius (‖-(p.2.1 : ℂ) - 1‖ ^ 2) u : ℂ) * (p.1 : ℂ)‖ at h
    simpa only [← hs, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hT.le] using h
  have hdu : ‖d‖ ≤ 2 * u := by
    rw [hdn, seamZeroTaperRadius]
    have hdiv : 2 * u / (‖s - 1‖ ^ 2 + u) ≤ u :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_nonneg hu.le (sub_nonneg.mpr ha), sq_nonneg u])
    linarith
  have hur : u * ‖filledBase x‖ ≤ 1 / 16 := by
    rw [← hsn, hs, norm_neg]
    calc
      u * ‖(p.2.1 : ℂ)‖ ^ 2 ≤ (1 / 16 * pantsTaper p.2.1) * ‖(p.2.1 : ℂ)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (fiberSeamRadius_lt_bound p.2.1.property _).le (sq_nonneg _)
      _ ≤ 1 / 16 := by nlinarith [pantsTaper_mul_norm_sq_le_one (p.2.1 : ℂ)]
  have hn : ‖seamZeroRadius s * d‖ * ‖filledBase x‖ ≤ 1 := by
    rw [norm_mul, mul_assoc]
    have hd' := mul_le_mul_of_nonneg_right hdu (norm_nonneg (filledBase x))
    have hρ := norm_seamZeroRadius_lt s
    nlinarith [mul_nonneg (norm_nonneg (seamZeroRadius s)) (show 0 ≤ 1 / 8 - ‖d‖ * ‖filledBase x‖ by linarith)]
  have ht := hq
  rw [seamZeroFilledChartIn_target] at ht
  have hne : s ^ 2 ≠ 0 ∧ s ^ 2 ≠ 1 := by
    constructor <;> intro he
    all_goals have h : 256 < ‖s ^ 2‖ := hw ▸ hr; rw [he] at h; norm_num at h
  have aux (B : Slit) (hb : s ^ 2 ∈ B.base) :
      ∃ f e : ℂ, (e = 1 ∨ e = -1) ∧ f ∉ punctures ∧ ‖f - e‖ * ‖filledBase x‖ ≤ 1 ∧
        x = bundleInclusion (B.pt (f, s ^ 2)) := by
    obtain ⟨hf, hx'⟩ := B.read (d := d) ht.1 hb
    let r := B.root (s ^ 2)
    have hsq : r ^ 2 = s ^ 2 := B.sqr _ hb
    have hr₀ : r ≠ 0 := (roots_avoid hsq hne).1
    have hse : s / r = 1 ∨ s / r = -1 := by
      rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq.symm) with h | h
      · exact Or.inl (by rw [h, div_self hr₀])
      · exact Or.inr (by rw [h, neg_div, div_self hr₀])
    refine ⟨s / r * (1 + seamZeroRadius s * d), s / r, hse, hf, ?_, hinv.symm.trans hx'⟩
    rcases hse with h | h <;> simpa [h, neg_sub_neg] using hn
  change ∃ f e : ℂ, _ ∧ _ ∧ _ ∧ _
  rcases (Set.ext_iff.mp baseA_union_baseB _).mpr hne with h | h
  · obtain ⟨f,e,he,hf,hb,hx'⟩ := aux slitA h
    exact ⟨f,e,he,hf,hb,.inl ⟨hw.symm ▸ h,hw.symm ▸ hx'⟩⟩
  · obtain ⟨f,e,he,hf,hb,hx'⟩ := aux slitB h
    exact ⟨f,e,he,hf,hb,.inr ⟨hw.symm ▸ h,hw.symm ▸ hx'⟩⟩

/-- The base of the seam-zero collar is the square of its pants coordinate, including over the filling. -/
theorem seamZeroBarCollar_filledBase (p : Domain) :
    filledBase (seamZeroBarCollar p) = (p.2.1 : ℂ) ^ 2 := by
  let x := seamZeroBarCollar p
  have hx := mem_chart p
  have hc := congrArg Prod.snd (seamZeroBarCollar_coordinates p)
  calc
    filledBase x = (E x).2 ^ 2 := by
      exact (congrArg filledBase (E.left_inv hx)).symm.trans (filledBase_coord (E.map_source hx))

    _ = _ := by rw [show (E x).2 = -(p.2.1 : ℂ) from hc, neg_sq]

/-- Native seam-zero fibers have bounded modulus. On the B disk their squared fiber coordinate
approaches the deleted orbit uniformly in normal height. -/
theorem seamZeroBarCollar_inner_sheet_orbit (p : Domain) (hw : (p.2.1 : ℂ) ^ 2 ≠ 1) :
    let w := (p.2.1 : ℂ) ^ 2
    ∃ f : ℂ, f ∉ punctures ∧ ‖f‖ < 3 / 2 ∧ (‖(p.2.1 : ℂ)‖ < 1 / 2 → ‖f ^ 2 - 1‖ ≤ ‖(p.2.1 : ℂ)‖ ^ 2) ∧
      ((w ∈ baseA ∧ seamZeroBarCollar p = bundleInclusion (ptA (f, w))) ∨
       (w ∈ baseB ∧ seamZeroBarCollar p = bundleInclusion (ptB (f, w)))) := by
  let q := E (seamZeroBarCollar p)
  let s := q.2
  let d := q.1
  have hx := mem_chart p
  have hs : s = -(p.2.1 : ℂ) := congrArg Prod.snd (seamZeroBarCollar_coordinates p)
  have he : s ^ 2 = (p.2.1 : ℂ) ^ 2 := by rw [hs, neg_sq]
  have hne : s ^ 2 ≠ 0 ∧ s ^ 2 ≠ 1 := he ▸ ⟨pow_ne_zero _ p.2.1.property.1, hw⟩
  have ht := E.map_source hx
  rw [seamZeroFilledChartIn_target] at ht
  have hd : d ∈ seamZeroNormalDisk := ht.1
  have hsmall (h : ‖(p.2.1 : ℂ)‖ < 1 / 2) : ‖(1 + seamZeroRadius s * d) ^ 2 - 1‖ ≤ ‖(p.2.1 : ℂ)‖ ^ 2 := by
    let u := fiberSeamRadius p.2.1 p.2.2
    have hu : 0 < u := fiberSeamRadius_pos p.2.1.property _
    have ht₀ := fiberSeamRadius_lt_bound p.2.1.property p.2.2
    have hT := (seamZeroTaperRadius_bounds (sq_nonneg (‖s - 1‖)) hu
      (ht₀.trans (by linarith [pantsTaper_lt_one p.2.1.val]))).1
    have hdn : ‖d‖ = seamZeroTaperRadius (‖s - 1‖ ^ 2) u := by
      have hh := congrArg (fun z : ℂ × ℂ ↦ ‖z.1‖) (seamZeroBarCollar_coordinates p)
      change ‖d‖ = ‖(seamZeroTaperRadius (‖-(p.2.1 : ℂ) - 1‖ ^ 2) u : ℂ) * (p.1 : ℂ)‖ at hh
      simpa only [← hs, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hT.le] using hh
    have ha : 1 / 4 ≤ ‖s - 1‖ ^ 2 := by
      have ht' := norm_sub_norm_le (1 : ℂ) s
      rw [norm_one, norm_sub_rev] at ht'
      have hn : ‖s‖ < 1 / 2 := by simpa [hs] using h
      nlinarith [sq_nonneg (‖s - 1‖ - 1 / 2)]
    have hd' : ‖d‖ ≤ 9 * u := by
      rw [hdn, seamZeroTaperRadius]
      have hdiv : 2 * u / (‖s - 1‖ ^ 2 + u) ≤ 8 * u :=
        (div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_nonneg hu.le (sub_nonneg.mpr ha), sq_nonneg u])
      linarith
    let δ := seamZeroRadius s * d
    have hδ : ‖δ‖ ≤ ‖(p.2.1 : ℂ)‖ ^ 2 / 10 := by
      change ‖seamZeroRadius s * d‖ ≤ _
      rw [norm_mul]
      have hm := mul_le_mul_of_nonneg_right (norm_seamZeroRadius_lt s).le (norm_nonneg d)
      change u < _ at ht₀
      linarith [pantsTaper_le_norm_sq (p.2.1 : ℂ)]
    have hδ' : ‖δ‖ ≤ 1 := by nlinarith [mul_self_lt_mul_self (norm_nonneg _) h]
    change ‖(1 + δ) ^ 2 - 1‖ ≤ _
    rw [show (1 + δ) ^ 2 - 1 = δ * (2 + δ) by ring, norm_mul]
    have ht' := norm_add_le (2 : ℂ) δ
    norm_num at ht'
    exact (mul_le_mul_of_nonneg_left (by linarith : ‖2 + δ‖ ≤ 3) (norm_nonneg δ)).trans (by linarith [norm_nonneg δ])
  have aux (B : Slit) (hb : s ^ 2 ∈ B.base) :
      ∃ f : ℂ, f ∉ punctures ∧ ‖f‖ < 3 / 2 ∧ (‖(p.2.1 : ℂ)‖ < 1 / 2 → ‖f ^ 2 - 1‖ ≤ ‖(p.2.1 : ℂ)‖ ^ 2) ∧ seamZeroBarCollar p = bundleInclusion (B.pt (f, s ^ 2)) := by
    obtain ⟨hf, hx'⟩ := B.read (d := d) hd hb
    let r := B.root (s ^ 2)
    have hsq : r ^ 2 = s ^ 2 := B.sqr _ hb
    have hr : r ≠ 0 := (roots_avoid hsq hne).1
    have hu : ‖s / r‖ = 1 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq.symm with h | h <;> simp [h, hr]
    have hsquare : (s / r) ^ 2 = 1 := by rw [div_pow, ← hsq, div_self (pow_ne_zero _ hr)]
    refine ⟨_, hf, ?_, (fun h ↦ ?_), (E.left_inv hx).symm.trans hx'⟩
    · change ‖s / r * (1 + seamZeroRadius s * d)‖ < 3 / 2
      rw [norm_mul, hu, one_mul]
      have hn := norm_add_le (1 : ℂ) (seamZeroRadius s * d)
      rw [norm_one, norm_mul] at hn
      have hm := mul_le_mul_of_nonneg_right (norm_seamZeroRadius_lt s).le (norm_nonneg d)
      linarith [show ‖d‖ < 5 from hd.2]
    · change ‖(s / r * (1 + seamZeroRadius s * d)) ^ 2 - 1‖ ≤ _
      simpa only [mul_pow, hsquare, one_mul] using hsmall h
  rcases (Set.ext_iff.mp baseA_union_baseB _).mpr hne with h | h
  · obtain ⟨f, hf, hb, hsq, hx'⟩ := aux slitA h
    exact ⟨f, hf, hb, hsq, .inl ⟨he ▸ h, he ▸ hx'⟩⟩
  · obtain ⟨f, hf, hb, hsq, hx'⟩ := aux slitB h
    exact ⟨f, hf, hb, hsq, .inr ⟨he ▸ h, he ▸ hx'⟩⟩

/-- Away from the filled base point the seam-zero collar has native fiber modulus below
`3/2` on either slit sheet. The lifted base coordinate is the square of the pants parameter. -/
theorem seamZeroBarCollar_inner_sheet (p : Domain) (hw : (p.2.1 : ℂ) ^ 2 ≠ 1) :
    let w := (p.2.1 : ℂ) ^ 2
    ∃ f : ℂ, f ∉ punctures ∧ ‖f‖ < 3 / 2 ∧
      ((w ∈ baseA ∧ seamZeroBarCollar p = bundleInclusion (ptA (f, w))) ∨
       (w ∈ baseB ∧ seamZeroBarCollar p = bundleInclusion (ptB (f, w)))) := by
  obtain ⟨f, hf, hn, _, hp⟩ := seamZeroBarCollar_inner_sheet_orbit p hw
  exact ⟨f, hf, hn, hp⟩

private theorem cornerScale_gt_three {w : ℂ} (hw : w ∈ baseEndAnnulus 1) :
    3 < ‖seamZeroCornerScale (Complex.sqrt w)‖ := by
  let s := Complex.sqrt w
  have hs : s ^ 2 = w := halfTurnRoot_sq _
  have hplus : 1 ≤ ‖s + 1‖ := by
    have hr := Complex.re_le_norm (s + 1)
    rw [Complex.add_re, Complex.one_re] at hr
    linarith [Complex.sqrt_re_nonneg w]
  have hprod : ‖s - 1‖ * ‖s + 1‖ = ‖w - 1‖ := by
    rw [← norm_mul, ← hs]
    congr 1
    ring
  have hsmall : ‖s - 1‖ < 1 / 4 := by
    have h := mul_le_mul_of_nonneg_left hplus (norm_nonneg (s - 1))
    rw [mul_one, hprod] at h
    exact h.trans_lt hw.2
  have hbig : 7 / 4 < ‖s + 1‖ := by
    have h := norm_sub_le (s + 1) (s - 1)
    rw [show (s+1) - (s-1) = (2 : ℂ) by ring] at h
    norm_num at h
    linarith
  have hscale : 1 ≤ ‖seamZeroScale s‖ := by
    have hn := Complex.normSq_nonneg (s - 1)
    rw [seamZeroScale, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  change 3 < ‖(s + 1) ^ 2 * seamZeroScale s‖
  rw [norm_mul, norm_pow]
  nlinarith [mul_le_mul_of_nonneg_left hscale (sq_nonneg ‖s+1‖),
    sq_nonneg (‖s+1‖ - 7 / 4)]

/-- On the regular rotating C region, points of the seam-zero collar have raw corner radius
strictly below one, uniformly in the seam-zero parameters. -/
theorem seamZeroBarCollar_regularC_radius (p : Domain) (q : ℂ × ℂ)
    (ht : fillInv q ∈ seamSevenProductChart.target)
    (he : seamZeroBarCollar p = seamSevenProductChart.symm (fillInv q)) : ‖q.2‖ < 1 := by
  rw [seamSevenProductChart_target] at ht
  let w := (fillInv q).2
  let f := (fillInv q).1
  let s := Complex.sqrt w
  let R := p.2.2
  have hC : w ∈ baseEndAnnulus 1 := ht.2
  have hU : fillInv q ∈ seamSevenRegion := ⟨ht.1.2, ht.2⟩
  have hread : ∃ B : Slit, w ∈ B.base ∧ B.root w = s ∧ seamZeroBarCollar p = bundleInclusion (B.pt (fillInv q)) := by
    rcases (Set.ext_iff.mp baseA_union_baseB w).mpr (baseEndAnnulus_one_avoids hC) with h | h
    · refine ⟨slitA, h, rfl, he.trans ?_⟩
      change bundleInclusion ((stationaryRegionChart seamSevenRegion seamSevenRegion_fixed).symm (fillInv q)) =
        bundleInclusion (ptA (fillInv q))
      rw [stationaryRegionChart_symm_of_mem_baseA _ _ _ ht.1.1 h hU, ptA_of_mem ⟨ht.1.1,h⟩]
    · refine ⟨slitB, h, seamZeroRootB_right (baseEndAnnulus_one_re hC), he.trans ?_⟩
      change bundleInclusion ((stationaryRegionChart seamSevenRegion seamSevenRegion_fixed).symm (fillInv q)) =
        bundleInclusion (ptB (fillInv q))
      rw [stationaryRegionChart_symm_of_mem_baseB _ _ _ ht.1.1 h hU, ptB_of_mem ⟨ht.1.1,h⟩]
  obtain ⟨B,hb,hr,hx⟩ := hread
  have htr : bundleInclusion (B.pt (f,w)) ∈ trunc R := hx ▸ ⟨p, (show p.2.2 ≤ R from le_rfl), rfl⟩
  have h := (native_mem B R ht.1.1 hb).mp htr
  change sheet R (B.root w) f ∨ sheet R (-B.root w) (-f) at h
  rw [hr] at h
  have hs : s ^ 2 = w := halfTurnRoot_sq _
  obtain ⟨h0,h1,hn⟩ := roots_avoid hs (B.avoids hb)
  rcases h with hp | hm
  · have hbnd := (show ‖(f-1) / seamZeroRadius s‖ ≤ _ from hp).trans_lt
      (bound_lt (pants_neg h0 hn) R)
    have hα : q.1 = s ^ 2 - 1 := by rw [hs]; change _ = (1 + _) - 1; ring
    have hcoord : (f-1) / seamZeroRadius s = q.2 * seamZeroCornerScale s := by
      change ((1 + q.1 ^ 2 * q.2) - 1) / _ = _
      rw [hα, seamZeroRadius, seamZeroCornerScale]
      field_simp [sub_ne_zero.mpr h1, seamZeroScale_ne_zero s]
      ring
    rw [hcoord, norm_mul] at hbnd
    nlinarith [mul_le_mul_of_nonneg_left (cornerScale_gt_three hC).le (norm_nonneg q.2)]
  · have hn' := roots_avoid (s := -s) ((neg_sq s).trans hs) (B.avoids hb)
    have hbnd := (show ‖(-f-1) / seamZeroRadius (-s)‖ ≤ _ from hm).trans_lt
      (bound_lt (pants_neg hn'.1 hn'.2.2) R)
    rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr (seamZeroRadius_ne_zero hn'.2.1))] at hbnd
    have htri := norm_add_le (-f-1) (f-2)
    rw [show -f-1+(f-2) = -(3 : ℂ) by ring, norm_neg] at htri
    norm_num at htri
    linarith [norm_seamZeroRadius_lt (-s), show ‖f-2‖ < 3/2 from ht.1.2]

/-- On the filled axis the same raw radius bound follows from the factor four in the
seam-zero normal coordinate. -/
theorem seamZeroBarCollar_coreC_radius (p : Domain) (q : fillBlock) (hα : (q : ℂ × ℂ).1 = 0)
    (he : seamZeroBarCollar p = OpenGlue.inr fillGlue q) : ‖(q : ℂ × ℂ).2‖ < 1 := by
  have htr : OpenGlue.inr fillGlue q ∈ trunc p.2.2 := he ▸ ⟨p, (show p.2.2 ≤ p.2.2 from le_rfl), rfl⟩
  have h := (fill_core p.2.2 q hα).mp htr
  have hs : Complex.sqrt (1 : ℂ) = 1 := by
    simpa only [one_pow] using slit_sqrt_sq_of_re_pos (s := 1) (by norm_num)
  have hcoord : seamZeroFillParameters q = (4 * (q : ℂ × ℂ).2, 1) := by
    norm_num [seamZeroFillParameters, hα, seamZeroCornerScale, seamZeroScale, hs, mul_comm]
  rw [hcoord] at h
  have hd := h.trans_lt (bound_lt (pants_neg one_ne_zero (by norm_num)) p.2.2)
  change ‖4 * (q : ℂ × ℂ).2‖ < 3 at hd
  rw [norm_mul] at hd
  norm_num at hd
  linarith

private theorem stationary_native_sheet
    (U : TopologicalSpace.Opens (ℂ × ℂ)) (hU : ∀ w f, (f, w) ∈ U → pw (-1) w f = f)
    {q : ℂ × ℂ} (hq : q ∈ (stationaryRegionOSpaceChart U hU).target) (p : Domain)
    (he : seamZeroBarCollar p = (stationaryRegionOSpaceChart U hU).symm q) :
    ∃ B : Slit, q.2 ∈ B.base ∧ (1 / 2 < q.2.re → B.root q.2 = Complex.sqrt q.2) ∧
      (sheet p.2.2 (B.root q.2) q.1 ∨ sheet p.2.2 (-B.root q.2) (-q.1)) := by
  rw [stationaryRegionOSpaceChart_target, stationaryRegionChart_target] at hq
  have read (B : Slit) (hb : q.2 ∈ B.base)
      (hx : seamZeroBarCollar p = bundleInclusion (B.pt q)) :=
    (native_mem B p.2.2 hq.1 hb).mp ⟨p, (show p.2.2 ≤ p.2.2 from le_rfl), hx⟩
  rcases (Set.ext_iff.mp baseA_union_baseB q.2).mpr hq.2.2 with ha | hb
  · refine ⟨slitA, ha, fun _ ↦ rfl, read slitA ha (he.trans ?_)⟩
    change bundleInclusion ((stationaryRegionChart U hU).symm q) = bundleInclusion (ptA q)
    rw [stationaryRegionChart_symm_of_mem_baseA U hU q hq.1 ha hq.2.1, ptA_of_mem ⟨hq.1, ha⟩]
  · refine ⟨slitB, hb, fun h ↦ seamZeroRootB_right h, read slitB hb (he.trans ?_)⟩
    change bundleInclusion ((stationaryRegionChart U hU).symm q) = bundleInclusion (ptB q)
    rw [stationaryRegionChart_symm_of_mem_baseB U hU q hq.1 hb hq.2.1, ptB_of_mem ⟨hq.1, hb⟩]

private theorem sheet_norm_sub_one {R : ℝ} {s f : ℂ} (hs : s ≠ 0 ∧ s ≠ 1 ∧ s ≠ -1)
    (h : sheet R s f) : ‖f - 1‖ < 3 / 100 := by
  have hd := (show ‖(f - 1) / seamZeroRadius s‖ ≤ _ from h).trans_lt
    (bound_lt (pants_neg hs.1 hs.2.2) R)
  rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr (seamZeroRadius_ne_zero hs.2.1))] at hd
  linarith [norm_seamZeroRadius_lt s]

/-- In a stationary chart, seam zero lies in the disk of radius 3/2.
Over C a point outside the rotating disk about 2 lies on the negative sheet,
whose displacement from -1 is at most the squared base displacement (X l.514–523). -/
theorem seamZeroBarCollar_stationary_bounds
    (U : TopologicalSpace.Opens (ℂ × ℂ)) (hU : ∀ w f, (f, w) ∈ U → pw (-1) w f = f)
    {q : ℂ × ℂ} (hq : q ∈ (stationaryRegionOSpaceChart U hU).target) (p : Domain)
    (he : seamZeroBarCollar p = (stationaryRegionOSpaceChart U hU).symm q) :
    ‖q.1‖ < 3 / 2 ∧ (q.2 ∈ baseEndAnnulus 1 → 2 < ‖q.1 - 2‖ → ‖q.1 + 1‖ ≤ ‖q.2 - 1‖ ^ 2) := by
  obtain ⟨B, hb, hroot, hp | hm⟩ := stationary_native_sheet U hU hq p he
  · have h := sheet_norm_sub_one (roots_avoid (B.sqr _ hb) (B.avoids hb)) hp
    have hu := norm_sub_norm_le q.1 (1 : ℂ)
    rw [norm_one] at hu
    refine ⟨by linarith, fun _ ho ↦ False.elim ?_⟩
    have ht := norm_sub_le (q.1 - 1) (1 : ℂ)
    rw [show q.1 - 1 - 1 = q.1 - 2 by ring, norm_one] at ht
    linarith
  · let s := B.root q.2
    have hs : s ^ 2 = q.2 := B.sqr _ hb
    have hs' := roots_avoid (s := -s) ((neg_sq s).trans hs) (B.avoids hb)
    have h := sheet_norm_sub_one hs' hm
    have hu := norm_sub_norm_le (-q.1) (1 : ℂ)
    rw [norm_neg, norm_one] at hu
    refine ⟨by linarith, fun hc _ ↦ ?_⟩
    have hplus : 1 ≤ ‖s + 1‖ := by
      have hr := Complex.re_le_norm (s + 1)
      rw [Complex.add_re, Complex.one_re] at hr
      have hsr : 0 ≤ s.re := by
        change 0 ≤ (B.root q.2).re
        rw [hroot (baseEndAnnulus_one_re hc)]
        exact Complex.sqrt_re_nonneg _
      linarith
    have hfactor : ‖s - 1‖ ≤ ‖q.2 - 1‖ := by
      rw [← hs, show s ^ 2 - 1 = (s - 1) * (s + 1) by ring, norm_mul]
      exact le_mul_of_one_le_right (norm_nonneg _) hplus
    let u := fiberSeamRadius s p.2.2
    have hsp : s ∈ PantsShear.pants := ⟨(roots_avoid hs (B.avoids hb)).1,
      (roots_avoid hs (B.avoids hb)).2.1⟩
    have hu₀ : 0 < u := fiberSeamRadius_pos hsp _
    have hden : 1 ≤ ‖-s - 1‖ ^ 2 := by
      rw [show -s - 1 = -(s + 1) by ring, norm_neg]
      nlinarith [sq_nonneg (‖s + 1‖ - 1)]
    have hdiv : 2 * u / (‖-s - 1‖ ^ 2 + u) ≤ 2 * u := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_nonneg hu₀.le (sub_nonneg.mpr hden), sq_nonneg u]
    have hrad : bound p.2.2 (-s) ≤ 3 * u := by
      simpa only [bound, neg_neg, seamZeroTaperRadius] using
        (show u + 2 * u / (‖-s - 1‖ ^ 2 + u) ≤ 3 * u by linarith)
    have hf := (show ‖(-q.1 - 1) / seamZeroRadius (-s)‖ ≤ _ from hm).trans hrad
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (seamZeroRadius_ne_zero hs'.2.1)),
      show -q.1 - 1 = -(q.1 + 1) by ring, norm_neg] at hf
    have ha := mul_le_mul_of_nonneg_left (norm_seamZeroRadius_lt (-s)).le
      (show 0 ≤ 3 * u by positivity)
    have hbnd : u < 1 / 16 * ‖s - 1‖ ^ 2 :=
      (fiberSeamRadius_lt_bound hsp _).trans_le
        (mul_le_mul_of_nonneg_left (pantsTaper_le_sub_one_sq s) (by norm_num))
    exact (by linarith : ‖q.1 + 1‖ ≤ ‖s - 1‖ ^ 2).trans (pow_le_pow_left₀ (norm_nonneg _) hfactor 2)


end ExoticS4.KnotBar
