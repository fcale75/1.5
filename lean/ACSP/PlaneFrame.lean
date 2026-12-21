import ACSP.PlanePosition

/-!
# The unitary restriction for a moving orthogonal frame

Work in the topology of the selected finite places. The remaining
condition is local conjugacy of the subgroups attached to nearby
frames, together with their maps of completions.
-/
namespace ACSP.Hermitian.QuaternionModel
open Filter Topology Detection
noncomputable section

variable {F D G E : Type} [Field F] [CharZero F] [DivisionRing D] [Algebra F D]
    [StarRing D] [CharZero D] [Group G] [Group E] [TopologicalSpace G]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {p : E →* G} {j : (B.hermitian d).group →* E}
    {J L : Type} [Group L] {R C M : J → Type} [∀ a, Group (R a)] [∀ a, Group (C a)]
    [∀ a, Group (M a)] {φ : ∀ a, R a →* E} {η : ∀ a, C a →* G}
    {l : ∀ a, Factor (M a) (C a)} {i : L →* G} {position : J → Prop}

abbrev PlaneFrame (B : QuaternionModel F D) (d : Fin 3 → Fˣ) :=
  (B.hermitian d).Frame (basis D 0)

def NearFrames (q : Projection B d (p.comp j)) (φ : ∀ a, R a →* E) (η : ∀ a, C a →* G)
    (l : ∀ a, Factor (M a) (C a)) (i : L →* G) (position : J → Prop) : Prop :=
  letI := q.places.topology
  ∀ U ∈ 𝓝 (1:G), ∃ W ∈ 𝓝 (basis D 1,basis D 2), ∀ f : B.PlaneFrame d, (f.w,f.z) ∈ W →
    ∃ a, position a ∧ (∀ g ∈ (B.hermitian d).special B.quad.toRingHom f.vectors,
      j g ∈ (φ a).range) ∧
        ∃ b ∈ U, ∃ h : L ≃* M a, ∀ g, η a ((l a).incl (h g)) = b * i g * b⁻¹

theorem family_at (h₁ : d 1 = 1) (h₂ : d 2 = 1)
    (q : Projection B d (p.comp j)) (near : NearFrames q φ η l i position) :
    FamilyPosition j p φ η l (j (B.basePoint d)) i position := by
  let := q.places.topology
  have := topology_ring q.places.inducing
  have := topology_star q.places.inducing q.places.st
  have := topology_inv q.places.inducing
  have := q.places.nondiscrete
  have := q.places.embedding.t1Space
  let := B.field_condition
  exact Form.family_position (B.form_continuous d) B B.quad.toRingHom (fun a => B.quad.commutes a)
    (small_ground B) (B.first_norm d) (B.orthogonal d (i := 0) (j := 1) (by decide))
    (by rw [B.normalized d h₁]; exact one_ne_zero)
    (z := basis D 2) (by rw [B.normalized d h₂]; exact one_ne_zero)
    (B.orthogonal d (by decide)) (B.orthogonal d (by decide)) q.op q.ct q.matrix near

end
end ACSP.Hermitian.QuaternionModel
