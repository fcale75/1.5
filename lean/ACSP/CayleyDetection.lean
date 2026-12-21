import ACSP.CayleyPlanes
import ACSP.DirectFactor

/-!
# Detection on the Cayley plane and the abelianization

The coefficient field in the vanishing theorem for a smaller group
may depend on that group. We therefore apply detection with prime
field coefficients before choosing any extension.
-/
namespace ACSP.Cayley
open Filter Topology Detection Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {K E J G : Type} [NontriviallyNormedField K] [NormedAddCommGroup E]
    [NormedSpace K E] [NormedAddCommGroup J] [NormedSpace K J]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ C A : Type} [Group Γ] [Group C] [Group A] [TopologicalSpace A]
    {I : Type} {F B L R : I → Type}
    [∀ i, Group (F i)] [∀ i, Group (B i)] [∀ i, Group (L i)]
    [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    {j : Γ →* C} {p : C →* A} {q : ∀ i, F i →* B i}
    {φ : ∀ i, F i →* C} {η : ∀ i, B i →* A}
    {l : ∀ i, Factor (L i) (B i)} {v : Factor G A} {s t : C}
    {D : Action K E J G}

variable [CharZero K] [CompleteSpace K] [CompleteSpace E] [FiniteDimensional K E]
    [TopologicalSpace C] [IsTopologicalGroup C] [TotallyDisconnectedSpace C]
    [∀ i, TopologicalSpace (F i)] [∀ i, IsTopologicalGroup (F i)]
    [∀ i, Group.IsPerfect (L i)] [Group.IsPerfect G]
    {W : Type} [Group W] [Group.IsPerfect W] [IsSimpleGroup (W ⧸ Subgroup.center W)]
    {w : Factor W A} {U : Subgroup A}
    (Y : Planes D j p q φ η l v s (p t) R)
    (dense : DenseRange j) (proper : IsProperMap p) (op : IsOpenMap p)
    (onto : Function.Surjective p)
    (cw : Centrality p.ker p w.incl.range) (cv : Centrality p.ker p v.incl.range)
    (nc : w.proj (p s) ∉ Subgroup.center W)
    (h : v.incl.range) (proj : p t = h.val) (comm : Commute (p t) (p s))
    (gen : Subgroup.closure (contracted h) = ⊤)
    (cp : IsCompact (U : Set A)) (small : (U : Set A) ∈ 𝓝 1)
    (cont : ∀ i, Continuous (φ i)) (square : ∀ i a, p (φ i a) = η i (q i a))
    (sur : ∀ i, Function.Surjective (q i))

include Y dense proper op onto cw cv nc h proj comm gen cp small cont square sur

theorem Planes.detect {k : Type} [Field k] (x : Kernel.X C p.ker k) (nz : x ≠ 0) :
    ∃ i, ∃ b : C, p b ∈ w.incl.range ∧
      restrictX k (cont i) (square i) (onX C p.ker k b x) ≠ 0 := by
  have := w.normal
  have := v.normal
  have := Group.IsPerfect.range w.incl
  have := Group.IsPerfect.range v.incl
  have := w.simple
  obtain ⟨i,_,b,hb,ne⟩ := varying dense proper op onto cw cv s _
    ((w.center_iff _).not.mpr nc) (w.conjugates (p s)) t h proj comm gen U cp
    cont square sur l (Y.geometry small) x nz
  exact ⟨i,b,hb,ne⟩

theorem Planes.invariant_prime
    (plane : ∀ i, ∀ ℓ : ℕ, ℓ.Prime → ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ),
      ∀ x : Kernel.X (F i) (q i).ker k, x = 0) :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∀ x : Kernel.X C p.ker (ZMod ℓ), x = 0 := by
  intro ℓ hp
  have hℓ := hp.out
  intro x
  by_contra nz
  obtain ⟨i,_,_,ne⟩ := Y.detect dense proper op onto cw cv nc h proj comm gen cp small
    cont square sur x nz
  obtain ⟨k,_,_,zero⟩ := plane i ℓ hℓ
  apply ne
  suffices ∀ y : Kernel.X (F i) (q i).ker (ZMod ℓ), y = 0 from this _
  intro y
  obtain ⟨f,rfl⟩ := (invariants (F i) (q i).ker (ZMod ℓ)).mkQ_surjective y
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  intro g
  apply Subtype.ext
  funext a
  exact prime_of_vanishing ℓ zero f.val f.property.1 f.property.2 g⁻¹ a

theorem Planes.abelianization [Group.IsPerfect Γ] [CompactSpace p.ker]
    [NonarchimedeanGroup p.ker] (κ : p.ker →* Multiplicative (ZMod 2)) (ck : Continuous κ)
    (surj : Function.Surjective κ) (met : Metaplectic C κ)
    (plane : ∀ i, ∀ ℓ : ℕ, ℓ.Prime → ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ),
      ∀ x : Kernel.X (F i) (q i).ker k, x = 0) :
    ∃ e : Ab p.ker ≃ₜ+ ZMod 2,
      ∀ a : p.ker, e (Additive.ofMul (Kernel.q p.ker a)) = (κ a).toAdd := by
  apply iso_of_vanishing j dense κ ck surj met
  intro ℓ hℓ
  have : Fact ℓ.Prime := ⟨hℓ⟩
  exact ⟨ZMod ℓ,inferInstance,inferInstance,Y.invariant_prime dense proper op onto cw cv nc h
    proj comm gen cp small cont square sur plane ℓ⟩

end
end ACSP.Cayley
