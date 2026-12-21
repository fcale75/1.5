import ACSP.IntegralDescent
import ACSP.PermutationPair

/-!
# Exclusion at a split place above two of odd local degree

Use the integral coordinate algebra of the ambient finite flat
model. Its coefficient field need only give a stable additive
subgroup spanning the residual representation. The two vectors
are found inside this subgroup. No passage to a scheme-theoretic
subgroup or quotient is needed for the pair.
-/
namespace ACSP.TwoLines
open Matrix IntegralPoints TensorProduct
open Algebra.TensorProduct (productMap)
open scoped Matrix
noncomputable section

variable {G W k R S A Ω : Type} [Group G] [Group W] [Field k]
    [CommRing R] [CommRing S] [Algebra R S] [Field Ω] [Algebra R Ω]
    [CommRing A] [Algebra R A] {ρ : G →* GL (Fin 2) k}
    {ε : Quadratic G} {j : W →* G} {I : Subgroup W}
    {τ : W →* (Ω ≃ₐ[R] Ω)}

structure Coordinates (A : Type) [CommRing A] [Algebra R A] (τ : W →* (Ω ≃ₐ[R] Ω))
    (ρ : G →* GL (Fin 2) k) (j : W →* G) where
  H : AddSubgroup (Fin 2 → k)
  span : Submodule.span k (H : Set (Fin 2 → k)) = ⊤
  stable : ∀ g, ∀ v ∈ H, (ρ (j g)).val *ᵥ v ∈ H
  Δ : A →ₐ[R] A ⊗[R] A
  P : H → A →ₐ[R] Ω
  sep : Function.Injective P
  law : ∀ x y a, productMap (P x) (P y) (Δ a) = P (x+y) a
  equiv : ∀ g (x y : H), (ρ (j g)).val *ᵥ x.val = y.val → ∀ a, τ g (P x a) = P y a

variable [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] [IsDiscreteValuationRing S]

structure OddExtension (S : Type) [CommRing S] [Algebra R S] (τ : W →* (Ω ≃ₐ[R] Ω))
    (ε : Quadratic G) (j : W →* G) where
  D : QuadraticRing R S
  ι : S →ₐ[R] Ω
  inj : Function.Injective ι
  fixed : ∀ z, IsIntegral R z → (∀ g, ε (j g) = 1 → τ g z = z) → ∃ s, ι s = z
  conj : ∀ g, ε (j g) ≠ 1 → ∀ s, ι (D.σ s) = τ g (ι s)

variable [CharP k 2] [Module.Finite R A]

theorem Coordinates.exclude (C : Coordinates A τ ρ j) (E : OddExtension S τ ε j)
    (ker : ∀ g, ε (j g) = 1 → ρ (j g) = 1)
    {w : W} (swap : ε (j w) ≠ 1) (nontrivial : ρ (j w) ≠ 1) : False := by
  have inv (x : C.H) (a : A) (g : W) (hg : ε (j g) = 1) : τ g (C.P x a) = C.P x a :=
    C.equiv g x x (by rw [ker g hg,Units.val_one,one_mulVec]) a
  obtain ⟨Q,inj,eq,law⟩ := descend (H := (ε.comp j).ker) (τ := τ)
    E.inj C.Δ C.P C.sep C.law E.fixed inv
  obtain ⟨P,hx,hy⟩ := permutation_in C.H C.span C.stable ker swap nontrivial
  let x : C.H := ⟨P.x,hx⟩
  let y : C.H := ⟨P.y,hy⟩
  have two : x+x = 0 := by
    apply Subtype.ext
    funext i
    exact CharTwo.add_self_eq_zero (P.x i)
  have equiv (u v : C.H) (h : (ρ (j w)).val *ᵥ u.val = v.val) (a : A) :
      E.D.σ (Q u a) = Q v a := by
    apply E.inj
    rw [E.conj w swap,eq,eq,C.equiv w u v h]
  obtain ⟨xy,yx⟩ := P.exchange w swap
  apply no_exchange E.D C.Δ Q inj (x := x) (y := y) law
    (fun h => P.distinct (congrArg Subtype.val h)) two
  · exact equiv 0 0 (mulVec_zero _)
  · apply equiv
    change (ρ (j w)).val *ᵥ (P.x + P.y) = P.x + P.y
    rw [mulVec_add,xy,yx,add_comm]
  · exact equiv x y xy
  · exact equiv y x yx

variable [TopologicalSpace G] {B : GL (Fin 2) k}

theorem Sign.no_flat (s : Sign (basisChange ρ B) ε)
    (det : ∀ g, (ρ g).val.det = 1)
    (normal : I.Normal) (power : ∀ g ∈ I, ∃ n : ℕ, ρ (j g) ^ (2^n) = 1)
    {w : W} (hw : w ∈ I) (swap : ε (j w) ≠ 1)
    (C : Coordinates A τ ρ j) (E : OddExtension S τ ε j) : False :=
  C.exclude E (fun _ h => change_identity (s.local_identity det normal power hw swap h))
    swap (fun eq => swap (s.unramified (MonoidHom.mem_ker.mpr eq)))

end
end ACSP.TwoLines
