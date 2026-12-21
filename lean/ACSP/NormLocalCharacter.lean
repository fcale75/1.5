import ACSP.NormEigenvalue

/-! # Local action on functions of the form χ ∘ nr -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U : OpenSubgroup L.H}
    {p r : HeightOneSpectrum (𝓞 F)}
    {K : Type} [Field K]
    {χ : 𝔸ᶠ[F]ˣ →* Kˣ} {f : Classes Γ U.toSubgroup → K}
variable {H Z : Type} [Group H] [TopologicalSpace H] [CommGroup Z]
    [TopologicalSpace Z] {w : L.Place H} {ν : H →* Z}

open scoped Classical in
def atOnePlace (v : HeightOneSpectrum (𝓞 F)) : (v.adicCompletion F)ˣ →* 𝔸ᶠ[F]ˣ :=
  (coordinates F).symm.toMonoidHom.comp
    (RestrictedProduct.mulSingleMonoidHom (fun v => localUnits v) v)

theorem atOnePlace_eq (v : HeightOneSpectrum (𝓞 F)) {x : 𝔸ᶠ[F]ˣ} (hx : Supported v x) :
    atOnePlace v (component v x) = x := by
  classical
  apply (coordinates F).injective
  unfold atOnePlace
  rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.apply_symm_apply]
  apply RestrictedProduct.ext
  intro u
  by_cases e : u = v
  · subst u
    exact RestrictedProduct.mulSingle_eq_same _ _ _
  rw [coordinates_apply]
  have one : component u x = 1 := Units.ext (hx u e)
  rw [one]
  exact RestrictedProduct.mulSingle_eq_of_ne (fun v => localUnits v) (component v x) e

def LocalNormMap (N : Norms (F := F) L) (w : L.Place H) (ν : H →* Z) : Prop :=
  ∃ j : Z →* (w.v.adicCompletion F)ˣ, ∀ g, N.n w.v (w.chart g) = j (ν g)

theorem LocalNormMap.division {D : Type} [NormedDivisionRing D] (u : L.Place Dˣ) :
    LocalNormMap N u (u.localNorm N) :=
  ⟨MonoidHom.id _,fun _ => rfl⟩

theorem LocalNormMap.split {P : Type} [Field P] [TopologicalSpace P] (s : Split N P) :
    LocalNormMap N s.toPlace GeneralLinearGroup.det := by
  refine ⟨Units.map s.field.toMonoidHom,fun g => Units.ext ?_⟩
  exact s.det g

theorem NormForm.local_action (h : NormForm N χ f) (hw : LocalNormMap N w ν)
    {G : Type} [Group G] (S : Set H) (recip : G →* Z) (τ : G → K) :
    f ∘ DoubleCoset.mk Γ U.toSubgroup ∈ matching w.factor.incl ν S recip τ := by
  obtain ⟨j,hj⟩ := hw
  apply parameterSpace_le_matching
  refine Submodule.subset_span (Or.inl ⟨?_,χ.comp ((atOnePlace w.v).comp j),?_⟩)
  · have e : f ∘ DoubleCoset.mk Γ U.toSubgroup = fun x => (χ (N.ν x)).val := funext h
    rw [e]
    exact (h.locally_constant.comp_continuous N.continuous).comp Units.val
  intro g
  have eq : component w.v (N.ν (w.factor.incl g)) = j (ν g) := by
    rw [N.at_place,← hj]
    exact congrArg (N.n w.v) ((L.factor w.v).left (w.chart g))
  funext x
  change f (DoubleCoset.mk Γ U.toSubgroup (x*w.factor.incl g)) =
    (χ (atOnePlace w.v (j (ν g)))).val * f (DoubleCoset.mk Γ U.toSubgroup x)
  have sup : Supported w.v (N.ν (w.factor.incl g)) := N.support w.v _
  rw [← eq,atOnePlace_eq _ sup,h,h,map_mul,map_mul,Units.val_mul,mul_comm]

end
end ACSP.LocalGroups
