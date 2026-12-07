import ExoticS4.Paper.Manifold.ExceptionalCableStage
import ExoticS4.Paper.Manifold.TwoHandleBarTransport

/-!
# The cable attachment after the two handle bars

The original open copy of the core in the two-bar space carries both cable
collars. Gluing the cable cylinder there preserves the common core marking.
For rounded bar 45 the cable and both handle transports can therefore be read
at a single basepoint. With the tapered ends, the bar-03 comparison suffices
to kill the core image (X l.718–760, 786–839).
-/

set_option autoImplicit false

noncomputable section

open Set Topology

namespace ExoticS4.KnotBar.CableHandleAttachment

open CableBar ProductBar

variable (H K : KnotBarPiece) (a b c d : Fin 2 → ℤ)

local notation "X" => TwoHandleBarsSpace H K a b c d
local notation "ι" => twoHandleCoreMap H K a b c d

private theorem core_open : IsOpenEmbedding ι :=
  (BarAttachment.isOpenEmbedding_core _ K c d).comp (BarAttachment.isOpenEmbedding_core _ H a b)

/-- The given cable attaching chart transferred to the original core inside
the sequential handle-bar space. -/
def attachment (L : EndCollars) : OpenPartialHomeomorph X Cylinder :=
  ((core_open H K a b c d).toOpenPartialHomeomorph ι).symm.trans (CableBar.attachment L)

/-- The attachment uses precisely the images of the original cable collars. -/
theorem attachment_source (L : EndCollars) :
    (attachment H K a b c d L).source = ι '' (CableBar.attachment L).source := by
  ext p
  simp only [attachment, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, mem_inter_iff, mem_preimage, mem_range, mem_image]
  constructor
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact ⟨x, by simpa [(core_open H K a b c d).toOpenPartialHomeomorph_left_inv] using hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, by simpa [(core_open H K a b c d).toOpenPartialHomeomorph_left_inv] using hx⟩

private theorem attachment_core (L : EndCollars) (x : OSpace) :
    attachment H K a b c d L (ι x) = CableBar.attachment L x :=
  congrArg (CableBar.attachment L) (core_open H K a b c d).toOpenPartialHomeomorph_left_inv

/-- The result of gluing the cable cylinder to the space with bars 12 and 45. -/
abbrev Space (L : EndCollars) := OpenGlue (attachment H K a b c d L)

variable (L : EndCollars)

/-- Inclusion of the two-bar space into the cable attachment. -/
def handlesMap : C(X, Space H K a b c d L) :=
  ⟨OpenGlue.inl (attachment H K a b c d L), OpenGlue.continuous_inl⟩

/-- The shared inclusion of `OSpace` into the three-bar space. -/
def coreMap : C(OSpace, Space H K a b c d L) := (handlesMap H K a b c d L).comp ι

private theorem cable_agrees (x : OSpace) (hx : x ∈ (CableBar.attachment L).source) :
    OpenGlue.inr (attachment H K a b c d L) (CableBar.attachment L x) = coreMap H K a b c d L x := by
  rw [← attachment_core H K a b c d L x]
  apply (OpenGlue.inl_eq_inr _).symm
  rw [attachment_source]
  exact mem_image_of_mem _ hx

/-- Comparison from the cable attached to `O` alone. On the cylinder it is the
actual cylinder inclusion into the three-bar space. -/
def cableMap : C(CableBar.Space L, Space H K a b c d L) :=
  let h := cable_agrees H K a b c d L
  ⟨OpenGlue.lift _ _ h, OpenGlue.continuous_lift h (coreMap H K a b c d L).continuous OpenGlue.continuous_inr⟩

/-- The original core marking agrees along the two routes into the three-bar space. -/
@[simp] theorem cableMap_comp_core :
    (cableMap H K a b c d L).comp (CableBar.coreMap L) = coreMap H K a b c d L :=
  ContinuousMap.ext fun x ↦ OpenGlue.lift_inl _ _ (cable_agrees H K a b c d L) x

/-- Restriction of a based homomorphism on the three-bar space to the original core. -/
def coreRead {G : Type*} [Group G] (φ : PathGroup (Space H K a b c d L) (coreMap H K a b c d L oBase) →* G) :
    PathGroup OSpace oBase →* G :=
  φ.comp (PathGroup.map (coreMap H K a b c d L) oBase)

section Restricted

local notation "j" => coreMap H roundedProductBarPiece a b c d L
local notation "readCore" => coreRead H roundedProductBarPiece a b c d L

variable {G : Type*} [Group G] (h₁₂ : a 1 + b 1 = 0) (h₄₅ : c 1 + d 1 = 1)
  (φ : PathGroup (Space H roundedProductBarPiece a b c d L)
    (coreMap H roundedProductBarPiece a b c d L oBase) →* G)

include h₁₂ h₄₅ φ

private theorem restrictedStages :
    let i := readCore φ
    let p := i (pathClass oLoopP)
    let q := i (pathClass oLoopQ)
    let y := i (pathClass oLoopY)
    let B := i (pathClass oLoopB)
    let x := i (pathClass oLoopX5)
    (∃ ψ : PathGroup (CableBar.Space L) (CableBar.coreMap L oBase) →* G,
      ψ.comp (PathGroup.map (CableBar.coreMap L) oBase) = i) ∧
    (Commute B (p ^ 2) → ∃ τ : G, Commute τ x ∧ Commute τ (p * q * y)⁻¹ ∧ τ * p * τ⁻¹ = x ^ 2 * q ^ 2) ∧
    (p = q → Commute p y → Commute p B → Commute y B →
      ∃ τ : G, Commute τ (Pi1.slope p y B 2) ∧ τ * Pi1.slope p y B 4 * τ⁻¹ = (Pi1.slope p y B 5)⁻¹) := by
  let i := readCore φ
  let c₁ := twoHandleCoreMap H roundedProductBarPiece a b c d
  let f₁ := handlesMap H roundedProductBarPiece a b c d L
  let c₂ := CableBar.coreMap L
  let f₂ := cableMap H roundedProductBarPiece a b c d L
  have he : f₂.comp c₂ = j := cableMap_comp_core _ _ _ _ _ _ _
  let φ₁ := φ.comp (PathGroup.mapOfEq f₁ (x := c₁ oBase) (y := j oBase) rfl)
  let φ₂ := φ.comp (PathGroup.mapOfEq f₂ (x := c₂ oBase) (congrArg (fun k ↦ DFunLike.coe k oBase) he))
  have eq₁ : φ₁.comp (PathGroup.map c₁ oBase) = i := PathGroup.restrict_core_comp_of_eq c₁ f₁ j rfl φ
  have eq₂ : φ₂.comp (PathGroup.map c₂ oBase) = i := PathGroup.restrict_core_comp_of_eq c₂ f₂ j he φ
  have hh := twoHandleBars_transportStages H a b c d h₁₂ h₄₅ φ₁
  dsimp only at hh
  rw [eq₁] at hh
  exact ⟨⟨φ₂, eq₂⟩, hh⟩

end Restricted

section Matched
local notation "readCore" => coreRead H roundedProductBarPiece a b c d matchedEndCollars

variable {G : Type*} [Group G] (h₁₂ : a 1 + b 1 = 0) (h₄₅ : c 1 + d 1 = 1)
  (φ : PathGroup (Space H roundedProductBarPiece a b c d matchedEndCollars)
    (coreMap H roundedProductBarPiece a b c d matchedEndCollars oBase) →* G)

include h₁₂ h₄₅ φ

private theorem matched_stages :
    let i := readCore φ
    let p := i (pathClass oLoopP)
    let q := i (pathClass oLoopQ)
    let y := i (pathClass oLoopY)
    let B := i (pathClass oLoopB)
    let x := i (pathClass oLoopX5)
    (∃ g, ∃ p' ∈ Pi1.seamJ q y, ∃ k ∈ Pi1.seamJ q y,
      p = g * p' * g⁻¹ ∧ B = g * (k * (y * q ^ 2) * k⁻¹) * g⁻¹) ∧
    (Commute B (p ^ 2) → ∃ τ : G, Commute τ x ∧ Commute τ (p * q * y)⁻¹ ∧ τ * p * τ⁻¹ = x ^ 2 * q ^ 2) ∧
    (p = q → Commute p y → Commute p B → Commute y B →
      ∃ τ : G, Commute τ (Pi1.slope p y B 2) ∧ τ * Pi1.slope p y B 4 * τ⁻¹ = (Pi1.slope p y B 5)⁻¹) := by
  obtain ⟨⟨ψ, e⟩, hh⟩ := restrictedStages H a b c d matchedEndCollars h₁₂ h₄₅ φ
  have hc := matchedCable_globalTransport ψ
  dsimp only at hc
  rw [e] at hc
  exact ⟨hc, hh⟩

/-- Lemma 2.1 for the open three-bar model: the core image is abelian, its two
exchanged meridians agree, and bar 12 fixes x₂ and conjugates x₄ to x₅⁻¹
(X l.761–815). -/
theorem matchedCore_abelian_and_bar12 :
    let i := readCore φ
    let p := i (pathClass oLoopP)
    let y := i (pathClass oLoopY)
    let B := i (pathClass oLoopB)
    IsMulCommutative i.range ∧ p = i (pathClass oLoopQ) ∧
      ∃ τ : G, Commute τ (Pi1.slope p y B 2) ∧ τ * Pi1.slope p y B 4 * τ⁻¹ = (Pi1.slope p y B 5)⁻¹ := by
  intro i p y B
  have rel := bundleRel_map i ospace_bundleRel
  obtain ⟨cable, bar45, bar12⟩ := matched_stages H a b c d h₁₂ h₄₅ φ
  obtain ⟨g, p', hp', k, hk, hp, hb⟩ := cable
  obtain ⟨hpq, hpy, hpB, hyB⟩ := rel.abelian ⟨g, p', hp', k, hk, hp, hb⟩
    (bar45 (rel.comm_b_pp_of_cable hp' hk hp hb))
  exact ⟨(ospace_imageP_map_eq_range i) ▸ imageP_commutative hpq hpy hpB hyB, hpq, bar12 hpq hpy hpB hyB⟩

/-- Bar 03 and the exceptional cable match are the two remaining transports
needed to kill the entire core in a based image (X l.816–839). -/
theorem matchedCore_trivial_of_remaining :
    let i := readCore φ
    let p := i (pathClass oLoopP)
    let y := i (pathClass oLoopY)
    let B := i (pathClass oLoopB)
    (∃ τ : G, Commute τ (Pi1.slope p y B 3) ∧
      τ * Pi1.slope p y B 8 * τ⁻¹ = Pi1.slope p y B 3 * (Pi1.slope p y B 9)⁻¹) →
    (∃ g : G, g * Pi1.slope p y B 10 * g⁻¹ = Pi1.slope p y B 11 * (Pi1.slope p y B 7)⁻¹) →
      ∀ z, i z = 1 := by
  intro i p y B bar03 exc z
  obtain ⟨cable, bar45, bar12⟩ := matched_stages H a b c d h₁₂ h₄₅ φ
  apply ospace_hom_eq_one_of_barTransport i _ z
  exact Pi1.BarTransport.of_stages (bundleRel_map i ospace_bundleRel) cable bar45
    (fun hpq hpy hpB hyB ↦ ⟨bar12 hpq hpy hpB hyB, bar03, exc⟩)

end Matched

/-- The bar-03 comparison is needed only after the core image becomes abelian
and the two exchanged meridians agree (X l.800–839). -/
theorem taperedCore_trivial_of_bar03_stage {G : Type*} [Group G]
    (h₁₂ : a 1 + b 1 = 0) (h₄₅ : c 1 + d 1 = 1)
    (φ : PathGroup (Space H roundedProductBarPiece a b c d taperedEndCollars)
      (coreMap H roundedProductBarPiece a b c d taperedEndCollars oBase) →* G) :
    let i := coreRead H roundedProductBarPiece a b c d taperedEndCollars φ
    let p := i (pathClass oLoopP)
    let q := i (pathClass oLoopQ)
    let y := i (pathClass oLoopY)
    let B := i (pathClass oLoopB)
    (p = q → Commute p y → Commute p B → Commute y B →
      ∃ τ : G, Commute τ (Pi1.slope p y B 3) ∧
        τ * Pi1.slope p y B 8 * τ⁻¹ = Pi1.slope p y B 3 * (Pi1.slope p y B 9)⁻¹) →
      ∀ z, i z = 1 := by
  intro i p q y B bar03 z
  obtain ⟨⟨ψ, e⟩, bar45, bar12⟩ := restrictedStages H a b c d taperedEndCollars h₁₂ h₄₅ φ
  have cable := taperedCable_globalTransport ψ
  have exc := taperedCable_exceptionalStage ψ
  dsimp only at cable exc
  rw [e] at cable exc
  apply ospace_hom_eq_one_of_barTransport i _ z
  exact Pi1.BarTransport.of_stages (bundleRel_map i ospace_bundleRel) cable bar45
    (fun hpq hpy hpB hyB ↦ ⟨bar12 hpq hpy hpB hyB, bar03 hpq hpy hpB hyB, exc hpq hpy hpB hyB⟩)

/-- In the attachment with bars 12 and 45 and the tapered cable, the bar-03
comparison suffices to kill the entire core in every based image (X l.816–839). -/
theorem taperedCore_trivial_of_bar03 {G : Type*} [Group G]
    (h₁₂ : a 1 + b 1 = 0) (h₄₅ : c 1 + d 1 = 1)
    (φ : PathGroup (Space H roundedProductBarPiece a b c d taperedEndCollars)
      (coreMap H roundedProductBarPiece a b c d taperedEndCollars oBase) →* G) :
    let i := coreRead H roundedProductBarPiece a b c d taperedEndCollars φ
    let p := i (pathClass oLoopP)
    let y := i (pathClass oLoopY)
    let B := i (pathClass oLoopB)
    (∃ τ : G, Commute τ (Pi1.slope p y B 3) ∧
      τ * Pi1.slope p y B 8 * τ⁻¹ = Pi1.slope p y B 3 * (Pi1.slope p y B 9)⁻¹) →
      ∀ z, i z = 1 := by
  intro i p y B bar03
  exact taperedCore_trivial_of_bar03_stage H a b c d h₁₂ h₄₅ φ
    (fun _ _ _ _ ↦ bar03)

end ExoticS4.KnotBar.CableHandleAttachment
