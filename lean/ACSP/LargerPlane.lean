import ACSP.PlaneGeometry

/-!
# From the quaternionic plane to higher dimension

To prove the conclusion for the larger group it suffices to detect
restriction to a plane without prescribing any finite places. Use the
split factor Sp₆ of that plane. This implication is independent of the
ramification and hence also applies to the general case of Theorem B.
-/
namespace ACSP.Detection
open Kernel Topology Sp
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous

variable {Γ E G F B I P Q : Type*} [Group Γ] [Group E] [Group G] [Group F] [Group B]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace E] [IsTopologicalGroup E]
    [TotallyDisconnectedSpace E] [TopologicalSpace F] [IsTopologicalGroup F]
    [Fintype I] [DecidableEq I] [Nonempty I] [Field P] [CharZero P]
    [NontriviallyNormedField Q] [CharZero Q] [CompleteSpace Q]
    {p : E →* G} {j : Γ →* E} {q : F →* B} {φ : F →* E} {η : B →* G}
    {w : Factor (GroupSp I P) G} {v : Factor (GroupSp I Q) G} {s t : E}

theorem invariant_of_plane [CompactSpace p.ker]
    (dense : DenseRange j) (proper : IsProperMap p) (op : IsOpenMap p)
    (onto : Function.Surjective p) (K : Subgroup G) (cp : IsCompact (K : Set G))
    (small : (K : Set G) ∈ 𝓝 1)
    (ref : SplitReflection p w v s) (torus : SplitTorus p v s t)
    (ct : Continuous v.part) (cont : Continuous φ)
    (square : ∀ a, p (φ a) = η (q a)) (ontoH : Function.Surjective q)
    (l : Factor (GroupSp (Fin 3) Q) B)
    (compat : ∀ b, η (l.incl (l.proj b)) = v.part (η b))
    (emb : IsEmbedding (η.comp l.incl)) (inside : p t ∈ (η.comp l.incl).range)
    (pos : CoordinatePosition j p φ v s ⊤)
    {k : Type} [Field k] (zero : ∀ x : X F q.ker k, x = 0) : ∀ x : X E p.ker k, x = 0 := by
  have : Group.IsPerfect (GroupSp (Fin 3) Q) := Sp.perfect
  have geo := pos.geometry ct square compat emb (LocalPower.symplectic Q (Fin 3)) inside small
  intro x
  by_contra nx
  obtain ⟨_,_,nz⟩ := ref.coordinate torus dense proper op onto K cp ⊤ (fun _ _ => trivial)
    cont square ontoH l geo x nx
  exact nz (zero _)

theorem from_plane [CompactSpace p.ker] [NonarchimedeanGroup p.ker] [Group.IsPerfect Γ]
    (dense : DenseRange j) (proper : IsProperMap p) (op : IsOpenMap p)
    (onto : Function.Surjective p) (K : Subgroup G) (cp : IsCompact (K : Set G))
    (small : (K : Set G) ∈ 𝓝 1)
    (ref : SplitReflection p w v s) (torus : SplitTorus p v s t)
    (ct : Continuous v.part) (cont : Continuous φ)
    (square : ∀ a, p (φ a) = η (q a)) (ontoH : Function.Surjective q)
    (l : Factor (GroupSp (Fin 3) Q) B)
    (compat : ∀ b, η (l.incl (l.proj b)) = v.part (η b))
    (emb : IsEmbedding (η.comp l.incl)) (inside : p t ∈ (η.comp l.incl).range)
    (pos : CoordinatePosition j p φ v s ⊤)
    (κ : p.ker →* Multiplicative (ZMod 2)) (ck : Continuous κ)
    (surj : Function.Surjective κ) (met : Metaplectic E κ)
    (plane : ∀ ℓ : ℕ, ℓ.Prime →
      ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ), ∀ x : X F q.ker k, x = 0) :
    ∃ e : Ab p.ker ≃ₜ+ ZMod 2, ∀ a : p.ker, e (Additive.ofMul (Kernel.q p.ker a)) = (κ a).toAdd := by
  apply iso_of_vanishing j dense κ ck surj met
  intro ℓ hp
  obtain ⟨k,field,char,zero⟩ := plane ℓ hp
  exact ⟨k,field,char,invariant_of_plane (p := p) (q := q) (φ := φ) (η := η)
    dense proper op onto K cp small ref torus ct cont square ontoH l compat emb inside pos zero⟩

end ACSP.Detection
