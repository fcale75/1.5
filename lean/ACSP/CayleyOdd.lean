import ACSP.CayleyCompletion

/-!
# The type F₄ reduction to the odd ramification theorem for quaternionic planes

Here the smaller rational groups are the isometry groups of a
three-variable form. We put the distinguished coefficient first.
The odd ramification argument is applied separately to each algebra.
-/
namespace ACSP.Cayley
open Topology Detection Arithmetic Kernel Hermitian Hermitian.QuaternionModel OddDivision
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {K E J G : Type} [NontriviallyNormedField K] [NormedAddCommGroup E]
    [NormedSpace K E] [NormedAddCommGroup J] [NormedSpace K J]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ A : Type} [Group Γ] [Group A] [TopologicalSpace A]
    {I : Type} {B L R Δ M : I → Type}
    {F P : Type} {O : I → Type} [Field F] [NumberField F] [Field P] [CharZero P]
    [∀ i, NormedDivisionRing (O i)] [∀ i, StarRing (O i)] [∀ i, Algebra P (O i)]
    [∀ i, CharZero (O i)] [∀ i, IsUltrametricDist (O i)] [∀ i, NormedStarGroup (O i)]
    [∀ i, DivisionRing (Δ i)] [∀ i, StarRing (Δ i)] [∀ i, Algebra F (Δ i)]
    [∀ i, CharZero (Δ i)] [∀ i, Group (M i)] [∀ i, TopologicalSpace (M i)]
    {H : ∀ i, QuaternionModel F (Δ i)} {r : ∀ i, Ramified (H i) P (O i)}
    {d : Fin 3 → Fˣ}
    [∀ i, Group.IsPerfect ((r i).group d)]
    [∀ i, IsSimpleGroup ((r i).group d ⧸ Subgroup.center ((r i).group d))]
    [∀ i, Group (B i)] [∀ i, Group (L i)]
    [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    {ρ : Γ →* A} {q : ∀ i, ((H i).hermitian d).group →* B i}
    {φ : ∀ i, ((H i).hermitian d).group →* Γ} {η : ∀ i, B i →* A}
    {l : ∀ i, Factor (L i) (B i)} {v : Factor G A} {s : Γ} {T : A}
    {D : Action K E J G}

variable [IsTopologicalGroup A] [TotallyDisconnectedSpace A] [T2Space A]
    [∀ i, TopologicalSpace (B i)] [∀ i, IsTopologicalGroup (B i)]
    [∀ i, TotallyDisconnectedSpace (B i)] [∀ i, T2Space (B i)]
    {U : OpenSubgroup A} {V : ∀ i, OpenSubgroup (B i)}
    (Y : Planes D (MonoidHom.id Γ) ρ q φ η l v s T R)

variable [CharZero K] [CompleteSpace K] [CompleteSpace E] [FiniteDimensional K E]
    [∀ i, Group.IsPerfect (L i)] [Group.IsPerfect G] [Group.IsPerfect Γ]
    {W : Type} [Group W] [Group.IsPerfect W] [IsSimpleGroup (W ⧸ Subgroup.center W)]
    {w : Factor W A}

set_option maxHeartbeats 1400000 in
include Y in
theorem odd_restriction (cp : IsCompact (U : Set A)) (dense : DenseRange ρ)
    (cv : ∀ i, IsCompact (V i : Set (B i))) (dq : ∀ i, DenseRange (q i))
    (ct : ∀ i, Continuous (η i)) (diag : ∀ i x, ρ (φ i x) = η i (q i x))
    (levels : ∀ i, ∀ g ∈ V i, η i g ∈ U)
    (centralW : Centrality (p ρ U).ker (p ρ U) w.incl.range)
    (centralV : Centrality (p ρ U).ker (p ρ U) v.incl.range)
    (nc : w.proj (ρ s) ∉ Subgroup.center W)
    (inside : T ∈ v.incl.range) (comm : Commute T (ρ s))
    (gen : Subgroup.closure (contracted (⟨T,inside⟩ : v.incl.range)) = ⊤)
    (κ : (p ρ U).ker →* Multiplicative (ZMod 2)) (ck : Continuous κ)
    (surj : Function.Surjective κ) (met : Metaplectic (GroupOf ρ U) κ)
    (h₁ : d 1 = 1) (h₂ : d 2 = 1) (hd : ∀ i, (H i).definite)
    (norm : ∀ i, (H i).NormTheorem)
    (input : ∀ i, AdelicHypotheses (r i) (q i) (V i) (M i)) :
    ∃ e : Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2,
      ∀ x : (congruence ρ U cp).ker,
        e (Additive.ofMul (Kernel.q _ x)) = (κ (kernelEquiv ρ U cp x)).toAdd :=
  Y.lattice cp dense cv dq ct diag levels centralW centralV nc inside comm gen κ ck surj met
    (fun i => (input i).vanish (cv i) (dq i) h₁ h₂ (hd i) (norm i))

end
end ACSP.Cayley
