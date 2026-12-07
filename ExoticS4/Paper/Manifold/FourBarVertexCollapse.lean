import ExoticS4.Paper.Manifold.FourBarAttachment
import ExoticS4.Paper.Manifold.BarVanKampenCollapse

/-!
# Vertex groups in the four-bar attachment

After the original core group dies, each attached knot-bar group dies by its
peripheral normal generation. The right end of the tapered cable contains a
slice generating its cylinder group (X l.816–843). We take the induced maps
at every point of the four pieces.
-/

set_option autoImplicit false

noncomputable section

namespace ExoticS4.KnotBar.FourBarAttachment

open BarAttachment ProductBar

private theorem map_eq_one_along {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x y : X} (p : Path x y) (hf : PathGroup.map f x = 1) :
    PathGroup.map f y = 1 := by
  apply MonoidHom.ext
  intro g
  apply (PathGroup.conjPath (p.map f.continuous)).injective
  change PathGroup.conjPath _ (PathGroup.map f y g) = PathGroup.conjPath _ 1
  rw [← PathGroup.map_conjPath, hf, map_one]
  rfl

private theorem bar_image {Y : Type*} [TopologicalSpace Y] (S : SeamPair OSpace)
    (H : KnotBarPiece) (a b : Fin 2 → ℤ) (F : C(BarAttachment.Space S H a b, Y))
    (hf : PathGroup.map (F.comp (BarAttachment.coreMap S H a b)) oBase = 1) (y : H.Bar) :
    PathGroup.map (F.comp (barMap S H a b)) y = 1 := by
  let c := BarAttachment.coreMap S H a b
  let k := barMap S H a b
  let : PathConnectedSpace (BarAttachment.Space S H a b) := BarAttachment.pathConnectedSpace S H a b
  let ρ : Path (c oBase) (k y) := PathConnectedSpace.somePath _ _
  apply MonoidHom.ext
  intro g
  obtain ⟨β, rfl⟩ := pathClass_surjective y g
  have he := bar_loop_eq_one_of_core_eq_one (ContinuousMap.id OSpace) oBase S
    ⟨S.chart, S.isOpenEmbedding.continuous⟩ (fun _ ↦ rfl) H a b (PathGroup.map F (c oBase))
    (fun z ↦ by
      change PathGroup.map F (c oBase) (PathGroup.map c oBase z) = 1
      rw [← MonoidHom.comp_apply, ← PathGroup.map_comp]
      exact DFunLike.congr_fun hf z) ρ β
  change PathGroup.map F (c oBase) (PathGroup.conjPath ρ (pathClass (β.map k.continuous))) = 1 at he
  rw [PathGroup.map_conjPath F ρ, ← PathGroup.map_pathClass] at he
  apply (PathGroup.conjPath (ρ.map F.continuous)).injective
  simpa only [PathGroup.map_comp, MonoidHom.comp_apply, MonoidHom.one_apply, map_one] using he

private theorem mapOfEq_killed {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (F : C(Y, Z)) {x : X} {y : Y} (e : f x = y)
    (h : PathGroup.map (F.comp f) x = 1) (g : PathGroup X x) :
    PathGroup.map F y (PathGroup.mapOfEq f e g) = 1 := by
  subst y
  obtain ⟨β, rfl⟩ := pathClass_surjective x g
  have he := DFunLike.congr_fun h (pathClass β)
  simpa only [PathGroup.mapOfEq_pathClass, Path.cast_rfl_rfl, PathGroup.map_pathClass,
    Path.map_map, ContinuousMap.comp_apply, MonoidHom.one_apply] using he

private theorem cable_image {Y : Type*} [TopologicalSpace Y] (L : CableBar.EndCollars)
    (F : C(CableBar.Space L, Y)) (hf : PathGroup.map (F.comp (CableBar.coreMap L)) oBase = 1)
    (v : CableBar.Cylinder) : PathGroup.map (F.comp (CableBar.cylinderMap L)) v = 1 := by
  let r : CableBar.Band := ⟨1, by constructor <;> norm_num⟩
  let e := CableBar.rightEnd (v.1, r)
  apply map_eq_one_along _ (CableBar.across v.1 e.2 v.2)
  apply MonoidHom.ext
  intro g
  rw [PathGroup.map_comp, MonoidHom.comp_apply, MonoidHom.one_apply]
  apply CableBar.cylinder_image_eq_one_of_core L v.1 r
  exact mapOfEq_killed _ _ (CableBar.core_right_eq_cylinder L (v.1, r))
    (map_eq_one_along _ (PathConnectedSpace.somePath oBase _) hf)

variable (H₁₂ H₀₃ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ)

local notation "Y" => Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "T" => threeBarMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "L" => CableBar.taperedEndCollars
local notation "K" => roundedProductBarPiece
local notation "A" => CableHandleAttachment.handlesMap H₁₂ K a₁₂ b₁₂ a₄₅ b₄₅ L
local notation "S" => barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂
local notation "B" => CableHandleAttachment.cableMap H₁₂ K a₁₂ b₁₂ a₄₅ b₄₅ L

/-- Inclusion of the first bar through the three later attachments. -/
def barTwelveMap : C(H₁₂.Bar, Y) := (((T).comp A).comp (BarAttachment.coreMap S K a₄₅ b₄₅)).comp
  (barMap barTwelveSeamPair H₁₂ a₁₂ b₁₂)

/-- Inclusion of the rounded product bar through the cable and bar 03. -/
def barFortyFiveMap : C((K).Bar, Y) := ((T).comp A).comp (barMap S K a₄₅ b₄₅)

/-- Inclusion of the final bar directly into the four-bar gluing. -/
def finalBarMap : C(H₀₃.Bar, Y) := barMap (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅) H₀₃ a₀₃ b₀₃

/-- Inclusion of the tapered cylinder through the last attachment. -/
def cylinderMap : C(CableBar.Cylinder, Y) := (T).comp
  ⟨OpenGlue.inr (CableHandleAttachment.attachment H₁₂ K a₁₂ b₁₂ a₄₅ b₄₅ L), OpenGlue.continuous_inr⟩

variable (h₁₂ : a₁₂ 1 + b₁₂ 1 = 0) (h₄₅ : a₄₅ 1 + b₄₅ 1 = 1) (h₀₃ : a₀₃ 1 + b₀₃ 1 = 0)
include h₁₂ h₄₅ h₀₃

/-- The actual bar-12 inclusion kills the fundamental group at each bar point. -/
theorem map_barTwelve_eq_one (y : H₁₂.Bar) :
    PathGroup.map (barTwelveMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) y = 1 := by
  unfold barTwelveMap
  apply bar_image
  simp only [ContinuousMap.comp_assoc]
  exact map_core_eq_one H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ h₁₂ h₄₅ h₀₃

/-- The actual rounded bar-45 inclusion kills the fundamental group at each bar point. -/
theorem map_barFortyFive_eq_one (y : (K).Bar) :
    PathGroup.map (barFortyFiveMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) y = 1 := by
  let F := barFortyFiveToTwoHandleBars H₁₂ K a₁₂ b₁₂ a₄₅ b₄₅
  have hb : (((T).comp A).comp F).comp (barMap barFortyFiveSeamPair K a₄₅ b₄₅) =
      barFortyFiveMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ := by
    rw [ContinuousMap.comp_assoc, barFortyFiveToTwoHandleBars_comp_bar]
    rfl
  rw [← hb]
  apply bar_image
  rw [ContinuousMap.comp_assoc, barFortyFiveToTwoHandleBars_comp_core, ContinuousMap.comp_assoc]
  exact map_core_eq_one H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ h₁₂ h₄₅ h₀₃

/-- The final bar-03 inclusion kills the fundamental group at each bar point. -/
theorem map_finalBar_eq_one (y : H₀₃.Bar) :
    PathGroup.map (finalBarMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) y = 1 := by
  rw [show finalBarMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ =
    _ from (barZeroThreeMap_comp_bar H₁₂ H₀₃ _ _ _ _ _ _).symm]
  apply bar_image
  rw [barZeroThreeMap_comp_core]
  exact map_core_eq_one H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ h₁₂ h₄₅ h₀₃

/-- The tapered cable cylinder inclusion kills the fundamental group at every
cylinder point, including points outside the two end collars. -/
theorem map_cylinder_eq_one (v : CableBar.Cylinder) :
    PathGroup.map (cylinderMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) v = 1 := by
  have hb : ((T).comp B).comp (CableBar.cylinderMap L) =
      cylinderMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ := by
    apply ContinuousMap.ext
    intro x
    apply congrArg T
    simp only [CableHandleAttachment.cableMap, CableBar.cylinderMap, ContinuousMap.coe_mk,
      OpenGlue.lift_inr]
  rw [← hb]
  apply cable_image
  rw [ContinuousMap.comp_assoc, CableHandleAttachment.cableMap_comp_core]
  exact map_core_eq_one H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ h₁₂ h₄₅ h₀₃

end ExoticS4.KnotBar.FourBarAttachment
