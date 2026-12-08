module

public import ExoticS4.Paper.Sewing.CuffFractions
public import ExoticS4.Lib.Homological.EndTelescopeCompare
import all ExoticS4.Paper.Handles.JetTelescope

/-!
# The first-jet telescope is a shifted telescope

The coefficient telescope `FirstJet.placedLeftStages` at a placed first jet
(X l.6042–6063, 7624–7632) has stages `jetStage V r`, whose `(h, q)` part is
`V^{h - 2r, q + 2r}`. The shifted telescope `shiftTelescope` of
F l.3155–3179 along a chain endomorphism of bidegree `(-2, 2)` has stages
`V.evenShift (r · (-1)) (r · 2)`, whose `(h, q)` part is
`V^{h + 2 (r · (-1)), q + r · 2}`. The two gradings agree propositionally, not
definitionally. This file compares the two telescopes.

* **The jet as a shifted endomorphism.** Multiplication by the placed first jet
  is a chain endomorphism `FirstJet.placedLeftShift` of bidegree `(-2, 2)`, with
  the underlying map of every transition `placedLeftNext` (`placedLeftShift_f`).
* **The comparison.** The stagewise identity is a chain isomorphism
  `placedLeftCompare` from the jet telescope to the shifted telescope of the
  jet, matching the insertions (`placedLeftCompare_incl`,
  `placedLeftCompare_bijective`, `placedLeftCompare_quasiIso`).
* **Fractions.** The jet acts on the jet telescope by a chain map of bidegree
  `(-2, 2)` (`placedLeftEnd`) that moves the numerator at stage `r + 1` to stage
  `r` (`placedLeftEnd_incl_succ`). An inserted class vanishes exactly when a
  power of the jet kills it (`placedLeftIncl_mapH_eq_zero_iff`), and with `X`
  acting by the jet, insertion at stage zero is the localization of the
  cohomology of the cap value at the powers of `X`
  (`isLocalizedModule_placedLeft`).
* **Several jets.** A denominator word `placedLeftJetWord` multiplies by the
  product `listShift` of the shifted jets (`placedLeftJetWord_f`), and any two
  placed jets commute (`placedLeftShift_commute`). So the joint fractions of
  `isLocalizedModule_multiTelescope` apply to the shifted telescope of the
  product of the placed jets.

The geometric jets, the cap localization and its comparison with these
fractions remain inputs.
-/

public section

namespace ExoticS4.Handles

open DGCat GComplex Module Polynomial

variable {k : Type} [Field k] {C D : DGCat k}

/-! ### Jet stages as even shifts -/

/-- The jet stage `r` as an even shift, by the identity of the underlying
module. -/
@[expose] def jetStageToShift (V : GComplex k) (r : ℕ) :
    GComplex.Hom (jetStage V r) (V.evenShift ((r : ℤ) * (-1)) ((r : ℤ) * 2)) where
  f := LinearMap.id
  comm := rfl
  deg_le h q x hx :=
    GComplex.mem_deg_congr (A := V) (show x ∈ V.deg (h - 2 * r) (q + 2 * r) from hx)
      (by ring) (by ring)

/-- The even shift as the jet stage `r`, by the identity of the underlying
module. -/
@[expose] def shiftToJetStage (V : GComplex k) (r : ℕ) :
    GComplex.Hom (V.evenShift ((r : ℤ) * (-1)) ((r : ℤ) * 2)) (jetStage V r) where
  f := LinearMap.id
  comm := rfl
  deg_le h q x hx :=
    GComplex.mem_deg_congr (A := V)
      (show x ∈ V.deg (h + 2 * ((r : ℤ) * (-1))) (q + (r : ℤ) * 2) from hx) (by ring) (by ring)

theorem jetStageToShift_mapH (V : GComplex k) (r : ℕ) (ξ : V.H) :
    (jetStageToShift V r).mapH ξ = ξ := by
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  rfl

/-! ### The placed jet as a shifted chain endomorphism -/

variable (j : FirstJet C) (F : DGFunctor C D) (L : D.LeftModule) (b : C.Obj)

/-- Multiplication by the placed first jet on the cap value, as a chain
endomorphism of bidegree `(-2, 2)` (X l.6051–6063). -/
@[expose] def FirstJet.placedLeftShift :
    GComplex.Hom (L.obj (F.obj b)) ((L.obj (F.obj b)).evenShift (-1) 2) where
  f := L.actL (F.obj b) (F.obj b) ((F.map b b).f (j.cycle b))
  comm := (j.placedLeftNext F L b 0).comm
  deg_le _ _ _ hx := L.actL_mem (F.obj b) (F.obj b)
    ((F.map b b).deg_le _ _ (j.degree b)) hx (by omega) (by omega)

/-- Every transition of the jet telescope multiplies by the placed jet. -/
theorem FirstJet.placedLeftShift_f (r : ℕ) :
    (j.placedLeftShift F L b).f = (j.placedLeftNext F L b r).f :=
  rfl

/-- The stagewise identity from the jet telescope to the shifted telescope.
The stages of `placedLeftStages` are `jetStage` only propositionally outside
`Handles.JetTelescope` (`placedLeftStages_stage`), so this is the bridge. -/
noncomputable def FirstJet.placedLeftStageMap :
    DirectedComplex.StageMap (j.placedLeftStages F L b)
      (shiftTelescope (j.placedLeftShift F L b)) where
  app r := jetStageToShift _ r
  natural _ _ h x := j.placedLeftStep_apply F L b h x

/-- The stagewise identity from the shifted telescope to the jet telescope. -/
noncomputable def FirstJet.placedLeftStageMapInv :
    DirectedComplex.StageMap (shiftTelescope (j.placedLeftShift F L b))
      (j.placedLeftStages F L b) where
  app r := shiftToJetStage _ r
  natural _ _ h x := (j.placedLeftStep_apply F L b h x).symm

theorem FirstJet.placedLeftStageMapInv_app (r : ℕ) (x : ((j.placedLeftStages F L b).stage r).V) :
    ((j.placedLeftStageMapInv F L b).app r).f (((j.placedLeftStageMap F L b).app r).f x) = x := by
  exact rfl

theorem FirstJet.placedLeftStageMap_app (r : ℕ) (x : (L.obj (F.obj b)).V) :
    ((j.placedLeftStageMap F L b).app r).f (((j.placedLeftStageMapInv F L b).app r).f x) = x := by
  exact rfl

/-- The stagewise identity moves numerators between stages of the jet
telescope: the identification of stage `r` with the cap value commutes with
the identification of stage `s`. -/
@[expose] noncomputable def FirstJet.placedLeftRestage (r s : ℕ) :
    ((j.placedLeftStages F L b).stage r).V →ₗ[k] ((j.placedLeftStages F L b).stage s).V :=
  ((j.placedLeftStageMapInv F L b).app s).f ∘ₗ ((j.placedLeftStageMap F L b).app r).f

/-- The comparison of the jet telescope with the shifted telescope of the
placed jet (X l.6042–6063, F l.3155–3166). -/
noncomputable def FirstJet.placedLeftCompare :
    GComplex.Hom (j.placedLeftStages F L b).colimit
      (shiftTelescope (j.placedLeftShift F L b)).colimit :=
  (j.placedLeftStageMap F L b).colimitMap

/-- The inverse comparison. -/
noncomputable def FirstJet.placedLeftCompareInv :
    GComplex.Hom (shiftTelescope (j.placedLeftShift F L b)).colimit
      (j.placedLeftStages F L b).colimit :=
  (j.placedLeftStageMapInv F L b).colimitMap

/-- The comparison matches the insertions of numerators. -/
theorem FirstJet.placedLeftCompare_incl (r : ℕ) (x : ((j.placedLeftStages F L b).stage r).V) :
    (j.placedLeftCompare F L b).f (((j.placedLeftStages F L b).intoColimit r).f x) =
      (shiftIncl (j.placedLeftShift F L b) r).f (((j.placedLeftStageMap F L b).app r).f x) :=
  (j.placedLeftStageMap F L b).colimitMap_incl r x

theorem FirstJet.placedLeftCompareInv_incl (r : ℕ) (x : (L.obj (F.obj b)).V) :
    (j.placedLeftCompareInv F L b).f ((shiftIncl (j.placedLeftShift F L b) r).f x) =
      ((j.placedLeftStages F L b).intoColimit r).f (((j.placedLeftStageMapInv F L b).app r).f x) :=
  (j.placedLeftStageMapInv F L b).colimitMap_incl r x

theorem FirstJet.placedLeftCompareInv_compare (z : (j.placedLeftStages F L b).colimit.V) :
    (j.placedLeftCompareInv F L b).f ((j.placedLeftCompare F L b).f z) = z :=
  DirectedComplex.StageMap.colimitMap_leftInverse (j.placedLeftStageMap F L b)
    (j.placedLeftStageMapInv F L b) (j.placedLeftStageMapInv_app F L b) z

theorem FirstJet.placedLeftCompare_compareInv
    (z : (shiftTelescope (j.placedLeftShift F L b)).colimit.V) :
    (j.placedLeftCompare F L b).f ((j.placedLeftCompareInv F L b).f z) = z :=
  DirectedComplex.StageMap.colimitMap_leftInverse (j.placedLeftStageMapInv F L b)
    (j.placedLeftStageMap F L b) (j.placedLeftStageMap_app F L b) z

/-- The jet telescope and the shifted telescope are isomorphic chain
complexes. -/
theorem FirstJet.placedLeftCompare_bijective :
    Function.Bijective (j.placedLeftCompare F L b).f :=
  DirectedComplex.StageMap.colimitMap_bijective (j.placedLeftStageMap F L b)
    (j.placedLeftStageMapInv F L b) (j.placedLeftStageMapInv_app F L b)
    (j.placedLeftStageMap_app F L b)

theorem FirstJet.placedLeftCompare_quasiIso : (j.placedLeftCompare F L b).QuasiIso :=
  DirectedComplex.StageMap.colimitMap_quasiIso (j.placedLeftStageMap F L b)
    (j.placedLeftStageMapInv F L b) (j.placedLeftStageMapInv_app F L b)
    (j.placedLeftStageMap_app F L b)

theorem FirstJet.placedLeftCompare_mapH_incl (r : ℕ) (ξ : ((j.placedLeftStages F L b).stage r).H) :
    (j.placedLeftCompare F L b).mapH (((j.placedLeftStages F L b).intoColimit r).mapH ξ) =
      (shiftIncl (j.placedLeftShift F L b) r).mapH (((j.placedLeftStageMap F L b).app r).mapH ξ) :=
  (Hom.mapH_comp _ _ ξ).symm.trans
    ((Hom.mapH_congr (ψ := (shiftIncl (j.placedLeftShift F L b) r).comp
      ((j.placedLeftStageMap F L b).app r)) (j.placedLeftCompare_incl F L b r) ξ).trans
      (Hom.mapH_comp _ _ ξ))

theorem FirstJet.placedLeftCompareInv_mapH_incl (r : ℕ) (ξ : (L.obj (F.obj b)).H) :
    (j.placedLeftCompareInv F L b).mapH ((shiftIncl (j.placedLeftShift F L b) r).mapH ξ) =
      ((j.placedLeftStages F L b).intoColimit r).mapH
        (((j.placedLeftStageMapInv F L b).app r).mapH ξ) := by
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  exact (j.placedLeftStages F L b).colimit.cls_congr _ _ (j.placedLeftCompareInv_incl F L b r x)

theorem FirstJet.placedLeftCompareInv_mapH_compare (η : (j.placedLeftStages F L b).colimit.H) :
    (j.placedLeftCompareInv F L b).mapH ((j.placedLeftCompare F L b).mapH η) = η :=
  DirectedComplex.StageMap.colimitMap_mapH_leftInverse (j.placedLeftStageMap F L b)
    (j.placedLeftStageMapInv F L b) (j.placedLeftStageMapInv_app F L b) η

theorem FirstJet.placedLeftCompare_mapH_compareInv
    (η : (shiftTelescope (j.placedLeftShift F L b)).colimit.H) :
    (j.placedLeftCompare F L b).mapH ((j.placedLeftCompareInv F L b).mapH η) = η :=
  DirectedComplex.StageMap.colimitMap_mapH_leftInverse (j.placedLeftStageMapInv F L b)
    (j.placedLeftStageMap F L b) (j.placedLeftStageMap_app F L b) η

/-- An inserted class of the jet telescope vanishes exactly when a power of the
placed jet kills it (F l.3175–3179). -/
theorem FirstJet.placedLeftIncl_mapH_eq_zero_iff (r : ℕ)
    (ξ : ((j.placedLeftStages F L b).stage r).H) :
    ((j.placedLeftStages F L b).intoColimit r).mapH ξ = 0 ↔
      ∃ n : ℕ, (shiftMapH (j.placedLeftShift F L b) ^ n)
        (((j.placedLeftStageMap F L b).app r).mapH ξ) = 0 := by
  refine Iff.trans ?_ ((congrArg (· = 0) (j.placedLeftCompare_mapH_incl F L b r ξ)).to_iff.trans
    (shiftIncl_mapH_eq_zero_iff (j.placedLeftShift F L b) r _))
  constructor
  · intro h
    simp only [h, map_zero]
  · intro h
    rw [← j.placedLeftCompareInv_mapH_compare F L b
      (((j.placedLeftStages F L b).intoColimit r).mapH ξ)]
    simp only [h, map_zero]

/-! ### The inverted jet on the jet telescope -/

/-- The placed jet acting on its telescope, of bidegree `(-2, 2)`, transported
from the shifted telescope. -/
noncomputable def FirstJet.placedLeftEnd :
    GComplex.Hom (j.placedLeftStages F L b).colimit
      ((j.placedLeftStages F L b).colimit.evenShift (-1) 2) :=
  ((j.placedLeftCompareInv F L b).evenShiftMap (-1) 2).comp
    ((shiftTelescopeEnd (j.placedLeftShift F L b)).comp (j.placedLeftCompare F L b))

/-- The jet moves the numerator at stage `r + 1` to the same numerator at
stage `r` (F l.3160–3166). -/
theorem FirstJet.placedLeftEnd_incl_succ (r : ℕ)
    (x : ((j.placedLeftStages F L b).stage (r + 1)).V) :
    (j.placedLeftEnd F L b).f (((j.placedLeftStages F L b).intoColimit (r + 1)).f x) =
      ((j.placedLeftStages F L b).intoColimit r).f (j.placedLeftRestage F L b (r + 1) r x) := by
  change (j.placedLeftCompareInv F L b).f ((shiftTelescopeEnd (j.placedLeftShift F L b)).f
    ((j.placedLeftCompare F L b).f (((j.placedLeftStages F L b).intoColimit (r + 1)).f x))) = _
  rw [placedLeftCompare_incl]
  erw [shiftTelescopeEnd_incl_succ, placedLeftCompareInv_incl]
  rfl

/-- The jet action on the cohomology of the jet telescope. -/
@[expose] noncomputable def FirstJet.placedLeftEndH :
    Module.End k (j.placedLeftStages F L b).colimit.H :=
  shiftMapH (j.placedLeftEnd F L b)

theorem FirstJet.placedLeftCompareInv_mapH_shiftTelescopeEndH
    (η : (shiftTelescope (j.placedLeftShift F L b)).colimit.H) :
    (j.placedLeftCompareInv F L b).mapH (shiftTelescopeEndH (j.placedLeftShift F L b) η) =
      j.placedLeftEndH F L b ((j.placedLeftCompareInv F L b).mapH η) := by
  obtain ⟨r, ξ, rfl⟩ := exists_shiftIncl_mapH (j.placedLeftShift F L b) η
  rw [shiftTelescopeEndH_incl]
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  refine (j.placedLeftStages F L b).colimit.cls_congr _ _ ?_
  change (j.placedLeftCompareInv F L b).f
      ((shiftIncl (j.placedLeftShift F L b) r).f ((j.placedLeftShift F L b).f x)) =
    (j.placedLeftCompareInv F L b).f ((shiftTelescopeEnd (j.placedLeftShift F L b)).f
      ((j.placedLeftCompare F L b).f ((j.placedLeftCompareInv F L b).f
        ((shiftIncl (j.placedLeftShift F L b) r).f x))))
  rw [placedLeftCompare_compareInv, shiftTelescopeEnd_incl]

/-- The comparison on cohomology, as a linear equivalence from the shifted
telescope to the jet telescope. -/
@[expose] noncomputable def FirstJet.placedLeftCompareInvH :
    (shiftTelescope (j.placedLeftShift F L b)).colimit.H ≃ₗ[k]
      (j.placedLeftStages F L b).colimit.H :=
  { (j.placedLeftCompareInv F L b).mapH with
    invFun := (j.placedLeftCompare F L b).mapH
    left_inv := j.placedLeftCompare_mapH_compareInv F L b
    right_inv := j.placedLeftCompareInv_mapH_compare F L b }

/-- The jet action is invertible on the cohomology of the jet telescope
(F l.3155–3166). -/
theorem FirstJet.placedLeftEndH_bijective : Function.Bijective (j.placedLeftEndH F L b) := by
  have he : ⇑(j.placedLeftEndH F L b) = (j.placedLeftCompareInvH F L b) ∘
      (shiftTelescopeEndH (j.placedLeftShift F L b)) ∘ (j.placedLeftCompareInvH F L b).symm := by
    funext η
    change _ = (j.placedLeftCompareInv F L b).mapH
      (shiftTelescopeEndH (j.placedLeftShift F L b) ((j.placedLeftCompare F L b).mapH η))
    rw [placedLeftCompareInv_mapH_shiftTelescopeEndH, placedLeftCompareInv_mapH_compare]
  rw [he]
  exact (j.placedLeftCompareInvH F L b).bijective.comp
    ((shiftTelescopeEndH_bijective _).comp (j.placedLeftCompareInvH F L b).symm.bijective)

/-- Insertion at stage zero of the jet telescope as a `k[X]`-linear map, with
`X` acting by the jet on the cohomology of the cap value and on the
telescope. -/
@[expose] noncomputable def FirstJet.placedLeftFractionMap :
    AEval' (shiftMapH (j.placedLeftShift F L b)) →ₗ[k[X]] AEval' (j.placedLeftEndH F L b) :=
  (aevalEquiv _ _ (j.placedLeftCompareInvH F L b)
      (j.placedLeftCompareInv_mapH_shiftTelescopeEndH F L b)).toLinearMap ∘ₗ
    shiftFractionMap (j.placedLeftShift F L b)

theorem FirstJet.placedLeftFractionMap_of (ξ : (L.obj (F.obj b)).H) :
    j.placedLeftFractionMap F L b (AEval'.of _ ξ) =
      AEval'.of (j.placedLeftEndH F L b) (((j.placedLeftStages F L b).intoColimit 0).mapH
        (((j.placedLeftStageMapInv F L b).app 0).mapH ξ)) := by
  refine (aevalEquiv_of (shiftTelescopeEndH (j.placedLeftShift F L b)) (j.placedLeftEndH F L b)
    (j.placedLeftCompareInvH F L b) (j.placedLeftCompareInv_mapH_shiftTelescopeEndH F L b)
    (shiftInclH (j.placedLeftShift F L b) ξ)).trans ?_
  exact congrArg _ (j.placedLeftCompareInv_mapH_incl F L b 0 ξ)

/-- The cohomology of the first-jet telescope at a placed jet is the
localization of the cohomology of the cap value at the powers of the jet:
ordinary fractions `ξ / jⁿ` (X l.6042–6063, 7624–7632; F l.3155–3179). -/
theorem FirstJet.isLocalizedModule_placedLeft :
    IsLocalizedModule (Submonoid.powers (X : k[X])) (j.placedLeftFractionMap F L b) :=
  haveI := isLocalizedModule_shiftTelescope (j.placedLeftShift F L b)
  IsLocalizedModule.of_linearEquiv _ _ _

/-! ### Several placed jets -/

/-- Two placed first jets commute on the cap value, by centrality. -/
theorem FirstJet.placedLeftShift_commute (j' : FirstJet C) :
    Commute (j.placedLeftShift F L b).f (j'.placedLeftShift F L b).f := by
  refine LinearMap.ext fun x => ?_
  change L.actL (F.obj b) (F.obj b) ((F.map b b).f (j.cycle b))
      (L.actL (F.obj b) (F.obj b) ((F.map b b).f (j'.cycle b)) x) =
    L.actL (F.obj b) (F.obj b) ((F.map b b).f (j'.cycle b))
      (L.actL (F.obj b) (F.obj b) ((F.map b b).f (j.cycle b)) x)
  rw [L.actL_actL, L.actL_actL]
  congr 1
  rw [D.compL_apply, D.compL_apply, ← F.map_comp, ← F.map_comp, ← C.compL_apply,
    ← C.compL_apply, j.central b b (j'.cycle b)]

/-- A denominator word multiplies by the product of the shifted placed jets
(X l.5483–5487, 6042–6063). -/
theorem placedLeftJetWord_f {ι : Type} (jets : ι → FirstJet C) (r : ℕ) (word : List ι) :
    (placedLeftJetWord jets F L b r word).f =
      (listShift (c := fun _ => -1) (b := fun _ => 2)
        (fun i => (jets i).placedLeftShift F L b) word).f := by
  induction word with
  | nil => rfl
  | cons i word ih =>
    change ((jets i).placedLeftShift F L b).f ∘ₗ (placedLeftJetWord jets F L b r word).f = _
    rw [ih]
    rfl

/-- The joint fractions at several placed jets: the shifted telescope of the
product of the placed jets over a list containing every index computes the
localization at the submonoid generated by the jets (F l.3155–3179,
X l.5483–5487). -/
theorem isLocalizedModule_placedLeftJets {ι : Type} (jets : ι → FirstJet C) (l : List ι)
    (hl : ∀ i, i ∈ l) :
    IsLocalizedModule (Submonoid.closure (Set.range (MvPolynomial.X : ι → MvPolynomial ι k)))
      (multiFractionMap (c := fun _ => -1) (b := fun _ => 2)
        (fun i => (jets i).placedLeftShift F L b)
        (fun i i' => (jets i).placedLeftShift_commute F L b (jets i')) l) :=
  isLocalizedModule_multiTelescope _ _ l hl

end ExoticS4.Handles
