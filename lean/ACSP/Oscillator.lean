import ACSP.SphericalPair

/-!
# The local rank-one lemma in three variables

The field is a proper nontrivially normed field of characteristic
zero, with an open bounded valuation ring O in which two is a unit.
The additive character has conductor O. The coefficient field is
algebraically closed. The only representation given is the one
being classified.

The coordinate maps form an equivariant injection into a direct
sum by Coordinates.directSum_injective and directSum_equivariant.
The final map is equivariant on the cyclic subspace of the pair
of ball indicators, which is the domain specified in the lemma.
-/
namespace ACSP.Weil.Model
open Axis Filter Topology
variable {k P X G Y : Type*} [Field k] [Field P] [AddCommGroup X] [Module P X]
    [TopologicalSpace X] [Group G] [AddCommGroup Y] [Module k Y]
    {ω : G →* Y ≃ₗ[k] Y} (M : Model P X ω)
    [CharP k 2] [NeBot (𝓝[≠] (0 : X))]

include M in
theorem core_nonzero : Nontrivial (Core k X) := by
  obtain ⟨y,hy,ny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot M.range_ne
  exact ⟨M.identify ⟨y,hy⟩,M.identify 0,fun e => ny (congrArg Subtype.val (M.identify.injective e))⟩

theorem core_irreducible (W : Submodule k (Core k X)) (nz : W ≠ ⊥) (stable : Stable M.coreAction W) :
    W = ⊤ := by
  obtain ⟨x,hx,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  have n : W.map M.embed ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
    ⟨M.embed x,⟨x,hx,rfl⟩,fun e => ne (M.embed_injective (e.trans M.embed.map_zero.symm))⟩
  have s : Stable ω (W.map M.embed) := by
    rintro g _ ⟨v,hv,rfl⟩
    exact ⟨_,stable g _ hv,M.embed_equivariant g v⟩
  apply top_unique
  intro f _
  obtain ⟨y,hy,eq⟩ := M.embed_mem _ n s f
  exact M.embed_injective eq ▸ hy

end ACSP.Weil.Model

namespace ACSP.Sp.Parameter.Base
open Weil Balls Filter Topology
noncomputable section
variable {k P V : Type} [NontriviallyNormedField P] [CharZero P] [ProperSpace P]
    [Field k] [AddCommGroup V] [Module k V]
    {O : Subring P} {ψ : P → kˣ} (A : Base O ψ)
    (val : ∀ a : P, a ∈ O ∨ a⁻¹ ∈ O)
    {ρ : GroupSp (Fin 3) P →* V ≃ₗ[k] V}

structure Conclusion [CharP k 2] (ρ : GroupSp (Fin 3) P →* V ≃ₗ[k] V) where
  R : Representatives O
  J : Type
  B : Coordinates J ρ (fun i => A.Ω (R.param i))
  copy : ∃ j, ∃ T : Axis.Core k (Fin 3 → P) →ₗ[k] V, Function.Injective T ∧
    ∀ g f, T (A.π (R.param j) g f) = ρ g (T f)
  image : ∀ x, Spherical O ρ x → ∀ i, B.p i x ≠ 0 →
    R.unit (B.parameter i) ∧ B.p i x = (B.p i x).val 0 • A.ball (Fin 3)
  pair :
    let φ := A.ball (Fin 3)
    let W := Test k (Fin 3) P
    ∃ j l : R.values, j ≠ l ∧ (∀ i, R.unit i ↔ i = j ∨ i = l) ∧
      ∀ x, Spherical O ρ x → ∃ T : W × W →ₗ[k] V, T (φ,φ) = x ∧ ∀ g y,
        y ∈ Coordinates.pairOrbit (fun i => A.Ω (R.param i)) j l φ →
          T (((A.Ω (R.param j) g).prodCongr (A.Ω (R.param l) g)) y) = ρ g (T y)

include val in
theorem oscillator [IsAlgClosed k] (ℓ : ℕ) [CharP k ℓ]
    (sm : ∀ x, IsLocallyConstant (fun g => ρ g x))
    (fixed : ∀ x, (∀ g, ρ g x = x) → x = 0)
    (rank : ∀ x M, M.IsSymm → freq A.add ρ M x → M.rank ≤ 1)
    {v : V} (nv : v ≠ 0) :
    ∃ h : ℓ = 2,
      let _ : CharP k 2 := h ▸ (inferInstance : CharP k ℓ)
      Nonempty (Conclusion A ρ) := by
  obtain ⟨two,D,e,R⟩ := A.rank_one_characteristic val ℓ sm fixed rank nv
  let _ : CharP k 2 := two ▸ (inferInstance : CharP k ℓ)
  have cl : IsClopen (O : Set P) := ⟨A.integral.compact.isClosed,A.integral.isOpen⟩
  obtain ⟨L⟩ : Nonempty (Representatives O) := by
    rw [← e]
    exact local_representatives D (by rw [e]; exact cl)
  obtain ⟨B⟩ := A.embedding (a := L.param) R fixed L.covers
  refine ⟨two,⟨⟨L,_,B,constituent B nv,?_,L.spherical A val B⟩⟩⟩
  intro x fix i hi
  obtain ⟨m,inv,q⟩ := spherical_image B (fun j => L.normal _ j.property) fix i hi
  exact ⟨⟨m,inv⟩,q⟩

end
end ACSP.Sp.Parameter.Base
