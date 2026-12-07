import ExoticS4.Paper.Manifold.BarZeroThreeGlobalTransport
import ExoticS4.Paper.Manifold.CableHandleAttachment

/-!
# Core collapse after four successive bar attachments

The normalized bar-03 pair lies in the open copy of O inside the attachment
with bars 12 and 45 and the tapered cable. The single bar-03 attachment maps
into this four-bar space over the same marked core. Restricting one based
homomorphism along these two routes supplies all stages of the core collapse
(X l.761–839).
-/

set_option autoImplicit false

noncomputable section

open Set Topology

namespace ExoticS4.KnotBar.FourBarAttachment

open BarAttachment ProductBar

variable (H₁₂ H₀₃ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ)

local notation "X" => CableHandleAttachment.Space H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅ CableBar.taperedEndCollars
local notation "ι" => CableHandleAttachment.coreMap H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅ CableBar.taperedEndCollars

private theorem core_open : IsOpenEmbedding ι :=
  OpenGlue.isOpenEmbedding_inl.comp <|
    (BarAttachment.isOpenEmbedding_core _ roundedProductBarPiece a₄₅ b₄₅).comp
      (BarAttachment.isOpenEmbedding_core _ H₁₂ a₁₂ b₁₂)

/-- The marked bar-03 seam pair in the open copy of the core inside the
three-bar space. -/
def seamPair : SeamPair X where
  chart := barZeroThreeMarkedSeamPair.chart.trans ((core_open H₁₂ a₁₂ b₁₂ a₄₅ b₄₅).toOpenPartialHomeomorph ι)
  source := by
    rw [OpenPartialHomeomorph.trans_source, barZeroThreeMarkedSeamPair.source]
    exact eq_univ_of_forall fun _ ↦ ⟨trivial, trivial⟩

/-- The result of gluing bar 03 after bars 12 and 45 and the tapered cable. -/
abbrev Space := BarAttachment.Space (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅) H₀₃ a₀₃ b₀₃

local notation "Y" => Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃

/-- The inclusion of the tapered three-bar space into the four-bar space. -/
def threeBarMap : C(X, Y) := BarAttachment.coreMap _ H₀₃ a₀₃ b₀₃

/-- The original core inclusion through all four attachments. -/
def coreMap : C(OSpace, Y) := (threeBarMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃).comp ι

local notation "j" => coreMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "S" => seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅
local notation "e" => attachment barZeroThreeMarkedSeamPair H₀₃ a₀₃ b₀₃

private theorem barZeroThree_agrees (x : OSpace) (hx : x ∈ (e).source) :
    barMap S H₀₃ a₀₃ b₀₃ (e x) = j x := by
  obtain ⟨t, rfl⟩ : x ∈ range barZeroThreeMarkedSeamPair.chart := by
    rwa [← SeamPair.target_eq_range, ← BarAttachment.attachment_source barZeroThreeMarkedSeamPair H₀₃ a₀₃ b₀₃]
  rw [attachment_chart]
  exact ((core_eq_bar_iff S H₀₃ a₀₃ b₀₃ _ _).2 ⟨t, rfl, rfl⟩).symm

/-- The single bar-03 attachment maps into the four-bar space by the common
core inclusion and the new bar inclusion. -/
def barZeroThreeMap : C(BarAttachment.Space barZeroThreeMarkedSeamPair H₀₃ a₀₃ b₀₃, Y) :=
  let g := barMap S H₀₃ a₀₃ b₀₃
  let h := barZeroThree_agrees H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  ⟨OpenGlue.lift j g h, OpenGlue.continuous_lift h (j).continuous g.continuous⟩

/-- The two core markings agree in the four-bar attachment. -/
@[simp] theorem barZeroThreeMap_comp_core :
    (barZeroThreeMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃).comp
      (BarAttachment.coreMap barZeroThreeMarkedSeamPair H₀₃ a₀₃ b₀₃) = j :=
  ContinuousMap.ext fun x ↦ OpenGlue.lift_inl _ _ (barZeroThree_agrees H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) x

/-- On the bar itself the comparison is the actual fourth bar inclusion. -/
@[simp] theorem barZeroThreeMap_comp_bar :
    (barZeroThreeMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃).comp
      (barMap barZeroThreeMarkedSeamPair H₀₃ a₀₃ b₀₃) = barMap S H₀₃ a₀₃ b₀₃ :=
  ContinuousMap.ext fun y ↦ OpenGlue.lift_inr _ _ (barZeroThree_agrees H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) y

/-- Every based homomorphism on the four-bar model kills the image of the
original core. The bar-03 shear sum is measured in raw section coordinates
(X l.816–839). -/
theorem core_trivial {G : Type*} [Group G]
    (h₁₂ : a₁₂ 1 + b₁₂ 1 = 0) (h₄₅ : a₄₅ 1 + b₄₅ 1 = 1) (h₀₃ : a₀₃ 1 + b₀₃ 1 = 0)
    (φ : PathGroup Y (j oBase) →* G) :
    ∀ z, φ (PathGroup.map j oBase z) = 1 := by
  let f₃ := threeBarMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  let f₀₃ := barZeroThreeMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  let c₀₃ := BarAttachment.coreMap barZeroThreeMarkedSeamPair H₀₃ a₀₃ b₀₃
  have he : f₀₃.comp c₀₃ = j := barZeroThreeMap_comp_core _ _ _ _ _ _ _ _
  let φ₃ := φ.comp (PathGroup.mapOfEq f₃ (x := ι oBase) (y := j oBase) rfl)
  let φ₀₃ := φ.comp (PathGroup.mapOfEq f₀₃ (x := c₀₃ oBase) (congrArg (fun k ↦ DFunLike.coe k oBase) he))
  have eq₃ : φ₃.comp (PathGroup.map ι oBase) = φ.comp (PathGroup.map j oBase) :=
    PathGroup.restrict_core_comp_of_eq ι f₃ j rfl φ
  have eq₀₃ : φ₀₃.comp (PathGroup.map c₀₃ oBase) = φ.comp (PathGroup.map j oBase) :=
    PathGroup.restrict_core_comp_of_eq c₀₃ f₀₃ j he φ
  have ht := barZeroThree_globalTransport H₀₃ a₀₃ b₀₃ h₀₃ φ₀₃
  have hc := CableHandleAttachment.taperedCore_trivial_of_bar03_stage H₁₂ a₁₂ b₁₂ a₄₅ b₄₅ h₁₂ h₄₅ φ₃
  dsimp only [CableHandleAttachment.coreRead] at hc
  dsimp only at ht
  rw [eq₃] at hc
  rw [eq₀₃] at ht
  exact hc ht

/-- In particular, the core inclusion induces the trivial homomorphism on
fundamental groups. -/
theorem map_core_eq_one
    (h₁₂ : a₁₂ 1 + b₁₂ 1 = 0) (h₄₅ : a₄₅ 1 + b₄₅ 1 = 1) (h₀₃ : a₀₃ 1 + b₀₃ 1 = 0) :
    PathGroup.map j oBase = 1 := by
  apply MonoidHom.ext
  intro z
  exact core_trivial H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ h₁₂ h₄₅ h₀₃ (MonoidHom.id _) z

end ExoticS4.KnotBar.FourBarAttachment
