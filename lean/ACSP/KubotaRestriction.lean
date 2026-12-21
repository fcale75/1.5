import ACSP.KubotaTorus

/-! # Restricting an extension to one plane, up to change of section -/
namespace ACSP.Kubota
noncomputable section
open Hecke QuadraticForms Kernel Kernel.Relations Matrix Sp
open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles TwoLines

theorem cochain_change {R G : Type} [Group R] [Group G] [TopologicalSpace R] [TopologicalSpace G]
    (b : measurableCocycles R) (c : measurableCocycles G) (f : R →* G)
    (t : R → Kernel.Circle) (h : ∀ x y, c.val (f x,f y) - b.val (x,y) = t x + t y - t (x*y))
    (w : relations R) :
    wordSign c f w.val.val = wordSign b (MonoidHom.id _) w.val.val := by
  let d := fun u => wordSign c f u - wordSign b (MonoidHom.id _) u - t (value R u)
  have add (x y) : d (x*y) = d x + d y := by
    unfold d
    rw [wordSign_mul,wordSign_mul,MonoidHom.id_apply,MonoidHom.id_apply,map_mul]
    have e := h (value R x) (value R y)
    rw [sub_eq_iff_eq_add.mp e]
    abel
  let χ := MonoidHom.mk' (fun u => Multiplicative.ofAdd (d u))
    (fun x y => congrArg Multiplicative.ofAdd (add x y))
  have zero : χ w.val.val = 1 := Abelianization.commutator_subset_ker χ w.val.property
  have ht : t 1 = 0 := by simpa [b.property.2.1,c.property.2.1] using (h 1 1).symm
  have e : d w.val.val = 0 := congrArg Multiplicative.toAdd zero
  unfold d at e
  rwa [show value R w.val.val = 1 from w.property,ht,sub_zero,sub_eq_zero] at e

open TopologicalSpace
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [PolishSpace K] [Bilinear K]

theorem plane_relation (a b : Kˣ) :
    parity (wordSign plane (MonoidHom.id (GroupSp (Fin 1) K))
      (RankOne.relation 0 a b).val.val) = pair a b := by
  let _ : MeasurableSpace (GroupSp (Fin 1) K) := borel _
  have h := torus_symbol (plane (K := K)) (fun _ _ => rfl) a b
  rw [RankOne.symbol_value] at h
  exact (congrArg parity h).trans (angle_parity _)

variable {F : Type} [Field F] [NumberField F]
    {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" v:max => HeightOneSpectrum.adicCompletion F v
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper

theorem nontrivial_plane (v : Pl) :
    HasDoubleClass (1 : Unit →* GroupSp (Fin 1) (Kᵥ v)) := by
  let _ : MeasurableSpace (GroupSp (Fin 1) (Kᵥ v)) := borel _
  let c := plane (K := Kᵥ v)
  refine ⟨QuotientAddGroup.mk' (borelBoundaries (1 : Unit →* GroupSp (Fin 1) (Kᵥ v))) c,?_,?_⟩
  · intro h
    obtain ⟨t,_,ht⟩ := (QuotientAddGroup.eq_zero_iff _).mp h
    obtain ⟨a,_,b,_,ne⟩ := hilbertAt_nontrivial v
    apply ne
    exact (plane_relation (localization v a) (localization v b)).symm.trans
      ((parity_one _).mpr (wordSign_boundary c t ht _))
  have e : c+c = 0 := Subtype.ext (funext fun p => plane_two p.1 p.2)
  rw [← map_add,e,map_zero]

def restricts (E : LocalDouble M) (v : Pl) (f : GroupSp (Fin 1) (Kᵥ v) →* M.G v) : Prop :=
  ∃ t : GroupSp (Fin 1) (Kᵥ v) → Kernel.Circle, ∀ x y,
    (E.c v).val (f x,f y) - angle (cocycle x y) = t x + t y - t (x*y)

theorem restriction_symbol (E : LocalDouble M) (v : Pl)
    (f : GroupSp (Fin 1) (Kᵥ v) →* M.G v) (h : restricts E v f) : E.planeSymbol v f := by
  obtain ⟨t,ht⟩ := h
  intro d _ a _
  rw [cochain_change plane (E.c v) f t ht]
  exact plane_relation (localization v d) (localization v a)

end
end ACSP.Kubota
