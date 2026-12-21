import ACSP.HamiltonTranslations

/-!
# Theorem A from the geometric translation operators

Two pullback identities at the auxiliary place specify the translates
of the common class. No map out of the Weil representation is supplied.
-/
namespace ACSP.Arithmetic.OddProduct
open Inversion Filter Topology Kernel Sp Sp.Parameter
attribute [local instance] symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {R G k N Z I J Y : Type} [Group R] [Group G] [Field k]
    [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    [AddCommGroup Y] [Module k Y] [TopologicalSpace G] [IsTopologicalGroup G]
    {ρ : R →* G} {U : OpenSubgroup G} {D : Evaluation k N Z} {A : Inversion.Action D R}
    [Fintype I] [DecidableEq I] {P : J → Type} [∀ j, NontriviallyNormedField (P j)]
    {B : OddProduct U I P} {v : J} {V : Inversion.Cover k} {L : V.Square}
    {base : V.H → Y → Z}

variable [CharP k 2] [T2Space G] [TotallyDisconnectedSpace G] [Group.FG (Arithmetic.lattice ρ U)]
    [∀ j, IsUltrametricDist (P j)] [∀ j, ProperSpace (P j)] [∀ j, CharZero (P j)]
    {M T M' T' : Type} [AddCommGroup M] [Module k M] [AddCommGroup T] [Module k T]
    [AddCommGroup M'] [Module k M'] [AddCommGroup T'] [Module k T']
    {E : Evaluation k M T} {E' : Evaluation k M' T'} {r₀ : M →ₗ[k] M} {t : M' →ₗ[k] M'}

set_option maxHeartbeats 1400000 in
theorem from_lifts (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (r : A.Δ) (places : ∀ j, TranslationData A ρ B L base r j)
    (reflect : B.reflection (ρ r.val))
    (i : Pull E D r₀ (A.middle r).toLinearMap)
    (tr : ∀ z, L.seq.Value V.onIdeal z 1 → Translates E r₀ E' t Y L z)
    (v : J) (a : P v)
    (plus : ∀ z e y, (places v).u (ReflectionRoot.shift B.axis a) (base z y) =
      i.classes ((tr z e).plus y))
    (minus : ∀ z e y, (places v).u (-(ReflectionRoot.shift B.axis a)) (base z y) =
      i.classes ((tr z e).minus y)) :
    (∃ z y, L.seq.Value V.onIdeal z 1 ∧ Detected A ρ U B.two (base z y)) ∧
      (∀ j, ((places j).place dense).result cp dense) ∧
      Infinite (Ab (congruence ρ U cp).ker) ∧ Infinite (congruence ρ U cp).ker := by
  refine from_geometry cp dense (fun j => (places j).place dense) r reflect i tr v a ?_
  intro z e y
  exact ((places v).pair z y a).trans (by rw [map_add,plus z e,minus z e])

end
end ACSP.Arithmetic.OddProduct
