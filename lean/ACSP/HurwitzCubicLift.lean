import ACSP.HurwitzRealization

/-! # Lifting the cubic operator and the finite symplectic action

Choose an integral lift of the inverse cubic generator whose linear
reduction at the odd prime is one. Removing its local component
preserves the action on level one and gives a commuting operator
on all characters. The other lifts have cubic determinant one.
-/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion Words LevelSpace FiniteModel Sp Sp.Parameter.Depth CentralRestriction
noncomputable section
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology
variable {S G : Type} [Group S] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {δ : S →* G} {U : OpenSubgroup G}
    {P : Type} [NontriviallyNormedField P] {O : Subring P}
    {F J : Type} [Field F] [Fintype F] [Group J] {N : Subgroup H}
    {R : Reduction N J} {C : CentralQuotient F J}
    {L : LinearLift R C} {π : Pˣ} {mem : π.val ∈ O} {D : Tower δ U (Fin 3) O}
local notation "Γ₀" => D.gamma mem 1
namespace FirstReduction
variable (M : FirstReduction L D mem)
variable {k : Type} [Field k]
variable [T2Space G] [TotallyDisconnectedSpace G] [Group.FG (ACSP.Arithmetic.lattice δ U)]
    [CharP k 2]
local notation "ρ₀" => D.representation k
local notation "B₀" => fixedSpace O (π.val^1) (ρ₀)
variable [N.Normal]

include M in
theorem cubic_lift :
    ∃ T : D.space k →ₗ[k] D.space k,
      (∀ g y, T ((ρ₀) g y) = (ρ₀) g (T y)) ∧
      ∀ x, T (M.realize k x) = M.realize k (operator (R.full k) x) := by
  obtain ⟨a,h⟩ := L.joint_onto (unit⁻¹,1)
  have hc : cubic (L.q a) = unit⁻¹ := congrArg Prod.fst h
  have hr : L.r a = 1 := congrArg Prod.snd h
  refine ⟨D.corrected mem 1 (M.φ a) (M.preserves a) k,
    D.corrected_commute mem 1 (M.φ a) (M.preserves a),fun x => ?_⟩
  have e := M.intertwine a x
  rw [hc,hr,map_one] at e
  rw [D.corrected_fixed mem 1 (M.φ a) (M.preserves a) (M.local_one a hr) (M.fixed x)]
  exact e.symm

theorem local_lift (g : J) :
    ∃ u : GroupSp (Fin 3) P, ∀ x, (ρ₀) u (M.realize k x) = M.realize k (onLevel R k g x) := by
  obtain ⟨t,rfl⟩ := C.onto g
  obtain ⟨a,h⟩ := L.joint_onto (1,t)
  have hc : cubic (L.q a) = 1 := congrArg Prod.fst h
  have hr : L.r a = t := congrArg Prod.snd h
  refine ⟨D.place.proj (δ (M.φ a)),fun x => ?_⟩
  have e := M.intertwine a x
  rw [hc,hr,D.turn_local mem 1 (M.φ a) (M.preserves a) (M.away a hc)] at e
  exact e.symm

include M in
theorem first_embedding {r : ℕ} (nz : (r:k) ≠ 0)
    (small : ‖π.val‖ < 1) (dvd : (⟨π.val,mem⟩ : O) ∣ (r:O)) :
    Nonempty (FirstEmbedding R (ρ₀) (B₀)) := by
  obtain ⟨T,c,e⟩ := M.cubic_lift (k := k)
  exact ⟨⟨M.realize k,M.realize_injective nz small dvd,M.fixed,T,c,e,M.local_lift⟩⟩

end FirstReduction
end
end ACSP.Hurwitz.Arithmetic
