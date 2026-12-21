import ACSP.PrimeInvariance
import ACSP.CayleyDetection
import ACSP.OddDimension

/-!
# Arithmetic completions of the quaternionic subgroups

Extend each rational homomorphism to arithmetic completions using
its map on the two adelic groups. The same pair of points works in
the arithmetic completion. No common level on the smaller groups
is required.
-/
namespace ACSP.Cayley
open Topology Detection Arithmetic Kernel
open scoped commutatorElement
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {K E J G : Type} [NontriviallyNormedField K] [NormedAddCommGroup E]
    [NormedSpace K E] [NormedAddCommGroup J] [NormedSpace K J]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ A : Type} [Group Γ] [Group A] [TopologicalSpace A]
    {I : Type} {F B L R : I → Type}
    [∀ i, Group (F i)] [∀ i, Group (B i)] [∀ i, Group (L i)]
    [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    {ρ : Γ →* A} {q : ∀ i, F i →* B i}
    {φ : ∀ i, F i →* Γ} {η : ∀ i, B i →* A}
    {l : ∀ i, Factor (L i) (B i)} {v : Factor G A} {s : Γ} {T : A}
    {D : Action K E J G}

variable [IsTopologicalGroup A] [TotallyDisconnectedSpace A] [T2Space A]
    [∀ i, TopologicalSpace (B i)] [∀ i, IsTopologicalGroup (B i)]
    [∀ i, TotallyDisconnectedSpace (B i)] [∀ i, T2Space (B i)]
    {U : OpenSubgroup A} {V : ∀ i, OpenSubgroup (B i)}
    (Y : Planes D (MonoidHom.id Γ) ρ q φ η l v s T R)

def Planes.complete
    (f : ∀ i, GroupOf (q i) (V i) →* GroupOf ρ U)
    (rat : ∀ i x, f i (j (q i) (V i) x) = j ρ U (φ i x)) :
    Planes D (j ρ U) (p ρ U) (fun i => p (q i) (V i)) f η l v (j ρ U s) T R where
  X := Y.X
  sq := Y.sq
  inv := by rw [← map_mul,Y.inv,map_one]
  base := Y.base
  proj := Y.proj
  incl := Y.incl
  Q := Y.Q
  localMap := Y.localMap
  factor := Y.factor
  axis := Y.axis
  image := Y.image
  fixed := Y.fixed
  conjugate := Y.conjugate
  torus := Y.torus
  points := by
    obtain ⟨O,op,acc,pts⟩ := Y.points
    refine ⟨O,op,acc,?_⟩
    intro γ hγ
    obtain ⟨i,a,ha,eq⟩ := pts γ hγ
    refine ⟨i,j (q i) (V i) a,?_,eq⟩
    rw [rat,ha,commutatorElement_def,commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv]
    rfl

variable [CharZero K] [CompleteSpace K] [CompleteSpace E] [FiniteDimensional K E]
    [∀ i, Group.IsPerfect (L i)] [Group.IsPerfect G] [Group.IsPerfect Γ]
    {W : Type} [Group W] [Group.IsPerfect W] [IsSimpleGroup (W ⧸ Subgroup.center W)]
    {w : Factor W A}

variable (cp : IsCompact (U : Set A)) (dense : DenseRange ρ)
    (cv : ∀ i, IsCompact (V i : Set (B i))) (dq : ∀ i, DenseRange (q i))
    (ct : ∀ i, Continuous (η i)) (diag : ∀ i x, ρ (φ i x) = η i (q i x))
    (levels : ∀ i, ∀ g ∈ V i, η i g ∈ U)
    (centralW : Centrality (p ρ U).ker (p ρ U) w.incl.range)
    (centralV : Centrality (p ρ U).ker (p ρ U) v.incl.range)
    (nc : w.proj (ρ s) ∉ Subgroup.center W)
    (inside : T ∈ v.incl.range) (comm : Commute T (ρ s))
    (gen : Subgroup.closure (contracted (⟨T,inside⟩ : v.incl.range)) = ⊤)
include Y cp dense cv dq ct diag levels centralW centralV nc inside comm gen

theorem Planes.lattice_invariance
    (plane : ∀ i, ∀ ℓ : ℕ, ℓ.Prime → ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ),
      ∀ x : Kernel.X (GroupOf (q i) (V i)) (p (q i) (V i)).ker k, x = 0) :
    PrimeInvariance ρ U := by
  obtain ⟨onto,op,proper⟩ := properties ρ U cp dense
  choose f cont rat square using fun i =>
    completion_map (q i) (V i) (cv i) ρ U cp (i := φ i) (η := η i) (ct i) (diag i) (levels i)
  let h : v.incl.range := ⟨T,inside⟩
  obtain ⟨t,ht⟩ := onto T
  have Z := Y.complete f rat
  have Z' : Planes D (j ρ U) (p ρ U) (fun i => p (q i) (V i)) f η l v (j ρ U s) (p ρ U t) R :=
    ht.symm ▸ Z
  have cm : Commute (p ρ U t) (p ρ U (j ρ U s)) := by rw [ht]; exact comm
  exact ⟨inferInstance,dense,Z'.invariant_prime (rational_dense ρ (cosetAction ρ U))
    proper op onto centralW centralV nc h ht cm gen cp (U.isOpen.mem_nhds U.one_mem)
    cont square (fun i => (properties _ _ (cv i) (dq i)).1) plane⟩

theorem Planes.lattice
    (κ : (p ρ U).ker →* Multiplicative (ZMod 2)) (ck : Continuous κ)
    (surj : Function.Surjective κ) (met : Metaplectic (GroupOf ρ U) κ)
    (plane : ∀ i, ∀ ℓ : ℕ, ℓ.Prime → ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ),
      ∀ x : Kernel.X (GroupOf (q i) (V i)) (p (q i) (V i)).ker k, x = 0) :
    ∃ e : Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2,
      ∀ x : (congruence ρ U cp).ker,
        e (Additive.ofMul (Kernel.q _ x)) = (κ (kernelEquiv ρ U cp x)).toAdd := by
  have h := Y.lattice_invariance cp dense cv dq ct diag levels centralW centralV nc inside comm gen plane
  have := compact_kernel ρ U cp
  have := open_basis (p ρ U).ker
  obtain ⟨e,eq⟩ := iso_of_vanishing (j ρ U) (rational_dense _ _) κ ck surj met h.vanish
  exact ⟨(abEquiv (kernelEquiv ρ U cp)).trans e,fun x => eq (kernelEquiv ρ U cp x)⟩

end
end ACSP.Cayley
