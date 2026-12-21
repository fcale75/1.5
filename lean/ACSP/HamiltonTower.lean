import ACSP.HamiltonPlace

/-!
# Theorem A conditional on the geometric and local data

Use the same compact open and coherent class at every odd place.
Only one distinguished place needs the calculation with two
opposite translates. The auxiliary operator is an integral
quarter turn on each of the other symplectic planes.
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

variable [CharP k 2] [T2Space G] [TotallyDisconnectedSpace G] [Group.FG (lattice ρ U)]
    [∀ j, IsUltrametricDist (P j)] [∀ j, ProperSpace (P j)] [∀ j, CharZero (P j)]
    {M T M' T' : Type} [AddCommGroup M] [Module k M] [AddCommGroup T] [Module k T]
    [AddCommGroup M'] [Module k M'] [AddCommGroup T'] [Module k T']
    {E : Evaluation k M T} {E' : Evaluation k M' T'} {r₀ : M →ₗ[k] M} {t : M' →ₗ[k] M'}

set_option maxHeartbeats 1400000 in
theorem from_geometry (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (places : ∀ j, AtPlace A ρ B L base j)
    (r : A.Δ) (reflect : B.reflection (ρ r.val))
    (i : Pull E D r₀ (A.middle r).toLinearMap)
    (tr : ∀ z, L.seq.Value V.onIdeal z 1 → Translates E r₀ E' t Y L z)
    (v : J) (a : P v)
    (image : ∀ z e y, let H := places v
      H.F z y (H.W.difference (S H.lc (ReflectionRoot.shift B.axis a) 0 H.φ)) =
        i.classes ((tr z e).plus y + (tr z e).minus y)) :
    (∃ z y, L.seq.Value V.onIdeal z 1 ∧ Detected A ρ U B.two (base z y)) ∧
      (∀ j, (places j).result cp dense) ∧
      Infinite (Ab (congruence ρ U cp).ker) ∧ Infinite (congruence ρ U cp).ker := by
  let H := places v
  have : NeBot (𝓝[≠] (0 : I → P v)) := punctured B.axis
  have : Group.IsPerfect (GroupSp I (P v)) := Sp.perfect
  obtain ⟨s,proj,sq⟩ := B.root reflect
  have one : H.W.val H.φ 0 = 1 := by rw [H.eval,H.one]
  let μ := S H.lc (ReflectionRoot.shift B.axis a) 0 H.φ
  have fix : ∀ z e y, H.ω ((H.factor z e y).π s.val) (H.W.difference μ) =
      H.W.difference μ := by
    intro z e y
    rw [H.projection,proj]
    exact ReflectionRoot.fixes_pair B.axis H.W H.cov H.φ
      (H.spherical _ (ReflectionRoot.integral B.axis (B.O v))) a
  have ker : ∀ z e y, B.two ≤ (H.factor z e y).π.ker := by
    intro z e y
    rw [H.projection]
    exact B.ker v
  obtain ⟨z,y,ev,det⟩ := from_inversion cp dense B.le L r i tr H.W one μ H.F
    H.factor ker image s fix sq
  rw [H.common] at det
  have all (j : J) := (places j).embedding cp dense ev det
  exact ⟨⟨z,y,ev,det⟩,all,(all v).2⟩

end
end ACSP.Arithmetic.OddProduct
