import ACSP.CayleyOdd
import ACSP.PlaneRows
import ACSP.RationalCoordinates

/-! # Applying odd ramification to the column groups in the Albert algebra -/
namespace ACSP.Cayley.Double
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
    {d : Fˣ}
    [∀ i, Group.IsPerfect ((r i).group (rowWeights d))]
    [∀ i, IsSimpleGroup ((r i).group (rowWeights d) ⧸ Subgroup.center ((r i).group (rowWeights d)))]
    [∀ i, Group (B i)] [∀ i, Group (L i)]
    [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    {ρ : Γ →* A} {q : ∀ i, isometries (gram (D := Δ i) (d : F)) →* B i}
    {φ : ∀ i, isometries (gram (D := Δ i) (d : F)) →* Γ} {η : ∀ i, B i →* A}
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
theorem odd_column_restriction (cp : IsCompact (U : Set A)) (dense : DenseRange ρ)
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
    (hd : ∀ i, (H i).definite)
    (norm : ∀ i, (H i).NormTheorem)
    (input : ∀ i, AdelicHypotheses (r i)
      ((q i).comp (columnEquiv (H i) d).toMonoidHom) (V i) (M i)) :
    ∃ e : Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2,
      ∀ x : (congruence ρ U cp).ker,
        e (Additive.ofMul (Kernel.q _ x)) = (κ (kernelEquiv ρ U cp x)).toAdd :=
by
  let α := fun i => columnEquiv (H i) d
  exact odd_restriction (r := r) (Y.reparam α) cp dense cv
    (fun i => change_dense (q i) (α i) (dq i)) ct (fun i x => diag i (α i x))
    levels centralW centralV nc inside comm gen κ ck surj met rfl rfl hd norm input

end
end ACSP.Cayley.Double
