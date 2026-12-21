import ACSP.ResidueAction

/-!
# The regular principal series argument of Lemma 4.3

The group hypotheses describe the principal group, a compact set
of integral representatives for Iwasawa decomposition, contraction
of the upper unipotent group and a compact generating set for the
torus. The same data work for every smooth representation.
-/
namespace ACSP.Picard
open Matrix Weil
open scoped Matrix

variable {G : Type} {B F I J k V T : Type*} [Group G] [CommGroup B] [Field F] [Field k]
    [AddCommGroup V] [Module k V] [Fintype J] [LinearOrder J] [CommGroup T]
    [TopologicalSpace G] [TopologicalSpace T]
    {P U : Subgroup G} {O : Subring F} {t q : ℕ} [Fact t.Prime]
    {π : O} {r : O →+* ZMod t} {ψ : F → kˣ} {ψ₀ : ZMod t → kˣ}
    {D : Blocks P (π^(q+1)) I J B} {τ : T →* G} {K : Set G}
    {δ : I → J → ZMod t → T}

structure SplitData (D : Blocks P (π^(q+1)) I J B) (U : Subgroup G)
    (τ : T →* G) (K : Set G) (δ : I → J → ZMod t → T) : Prop where
  unip : D.Unipotent U
  contract : ∀ S : Set U, S.Finite → ∃ g : G, ∀ u ∈ S, g * u.val * g⁻¹ ∈ P
  norm : ∀ t u, u ∈ U → τ t * u * (τ t)⁻¹ ∈ U
  cont : Continuous τ
  generators : ∃ S : Set T, IsCompact S ∧ Submonoid.closure S = ⊤
  compact : IsCompact K
  iw : Iwasawa U τ K
  integral : ∀ h ∈ K, ∀ i, ∃ C : GL J O, D.matrix i h = O.subtype.mapMatrix C.val
  upper : ∀ i j l, j < l → D.residue i (single j l (1 : ZMod t)) ∈ U
  torus : ∀ i j z, D.residue i (single j j z) = τ (δ i j z)

def Parameters (χ : T →* kˣ) (δ : I → J → ZMod t → T) (ψ₀ : ZMod t → kˣ)
    (d : I → J → ZMod t) : Prop :=
  ∀ i, ∃ σ : Equiv.Perm J, ∀ j z, χ (δ i j z) = ψ₀ (z * d i (σ j))

def DistinctOnUnits (χ : T →* kˣ) (δ : I → J → ZMod t → T) : Prop :=
  ∀ i j l, j ≠ l → χ (δ i j 1) ≠ χ (δ i l 1)

variable [TopologicalSpace F] (H : Conductor π r ψ ψ₀)
    {d : I → J → ZMod t} {χ : T →* kˣ}

omit [Fintype J] [LinearOrder J] [TopologicalSpace T] in
include H in
theorem distinct_on_units (reg : ∀ i, Function.Injective (d i))
    (params : Parameters χ δ ψ₀ d) : DistinctOnUnits χ δ := by
  intro i j l ne
  obtain ⟨σ,val⟩ := params i
  rw [val,val,one_mul,one_mul]
  exact (injective H.plus H.nt).ne ((reg i).ne (σ.injective.ne ne))

variable [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]
    [Finite I] [Nonempty J] [IsAlgClosed k] [IsTopologicalRing F] [CompactSpace O]
    {ρ : G →* V ≃ₗ[k] V} {v : V}

include H in
theorem SplitData.regular_series (L : SplitData D U τ K δ) (val : ∀ z : F, z ∈ O ∨ z⁻¹ ∈ O)
    (orders : ∀ N : OpenNormalSubgroup P,
      (Nat.card (P ⧸ N.toOpenSubgroup.toSubgroup) : k) ≠ 0)
    (sm : ∀ x, IsLocallyConstant (fun g => ρ g x))
    (irr : ∀ W, Stable ρ W → W ≠ ⊥ → W = ⊤)
    (nv : v ≠ 0) (reg : ∀ i, Function.Injective (d i)) (top : D.Highest ψ₀ r ρ v d) :
    ∃ A : Induced ρ U τ K v, Parameters A.χ δ ψ₀ d ∧ DistinctOnUnits A.χ δ := by
  obtain ⟨w,nw,surv⟩ := D.regular_jacquet H orders sm val L.unip L.contract nv reg top
  obtain ⟨S,cs,gen⟩ := L.generators
  obtain ⟨A⟩ := principal_series ρ U τ L.norm L.cont cs gen L.compact L.iw sm irr w nw surv
  obtain ⟨E⟩ := A.at_vector L.iw nv
  have params : Parameters E.χ δ ψ₀ d := fun i =>
    E.parameters H.plus H.nt (d i) (reg i) (D.residue i) (δ i) (L.upper i) (L.torus i)
      (fun h hh => D.residue_action top i h (L.integral h hh i))
  exact ⟨E,params,distinct_on_units H reg params⟩

end ACSP.Picard
