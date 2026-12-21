import ACSP.WildInterchange

/-!
# The permutation module inside the original residual representation

Once the kernel of the local quadratic character acts trivially,
any vector moved by a wild interchange and its translate form the
required pair. They are distinct nonzero vectors, hence independent
over the prime field of two elements. The pair is constructed in
the original representation before any change of basis.
-/
namespace ACSP.TwoLines
open Matrix
open scoped Matrix
noncomputable section

variable {G W k : Type} [Group G] [Group W] [Field k]
    {ρ : G →* GL (Fin 2) k} {B : GL (Fin 2) k}
    {ε : Quadratic G} {j : W →* G} {I : Subgroup W}

theorem quadratic_eq {a b : Multiplicative (ZMod 2)} (ha : a ≠ 1) (hb : b ≠ 1) :
    a = b := by
  have h : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b := by decide
  apply Multiplicative.toAdd.injective
  exact h _ _ (fun e => ha (Multiplicative.toAdd.injective e))
    (fun e => hb (Multiplicative.toAdd.injective e))

theorem quadratic_mul {a b : Multiplicative (ZMod 2)} (ha : a ≠ 1) (hb : b ≠ 1) :
    a * b = 1 := mul_eq_one_iff_eq_inv.mpr (quadratic_eq ha (inv_ne_one.mpr hb))

theorem change_identity {g : G} (eq : basisChange ρ B g = 1) : ρ g = 1 :=
  (MulAut.conj B).injective (eq.trans (map_one _).symm)

structure PermutationPair (ρ : G →* GL (Fin 2) k) (ε : Quadratic G) (j : W →* G) where
  x : Fin 2 → k
  y : Fin 2 → k
  nx : x ≠ 0
  ny : y ≠ 0
  distinct : x ≠ y
  fixed : ∀ g, ε (j g) = 1 → (ρ (j g)).val *ᵥ x = x ∧ (ρ (j g)).val *ᵥ y = y
  exchange : ∀ g, ε (j g) ≠ 1 → (ρ (j g)).val *ᵥ x = y ∧ (ρ (j g)).val *ᵥ y = x

theorem permutation_in (H : AddSubgroup (Fin 2 → k))
    (span : Submodule.span k (H : Set (Fin 2 → k)) = ⊤)
    (stable : ∀ g, ∀ v ∈ H, (ρ (j g)).val *ᵥ v ∈ H)
    (ker : ∀ g, ε (j g) = 1 → ρ (j g) = 1)
    {w : W} (swap : ε (j w) ≠ 1) (nontrivial : ρ (j w) ≠ 1) :
    ∃ P : PermutationPair ρ ε j, P.x ∈ H ∧ P.y ∈ H := by
  have moved : ∃ x ∈ H, (ρ (j w)).val *ᵥ x ≠ x := by
    by_contra! fixed
    apply nontrivial
    apply Units.ext
    apply Matrix.mulVec_injective
    funext x
    rw [Units.val_one,Matrix.one_mulVec]
    have mem : x ∈ Submodule.span k (H : Set (Fin 2 → k)) := by rw [span]; trivial
    induction mem using Submodule.span_induction with
    | mem x h => exact fixed x h
    | zero => rw [mulVec_zero]
    | add x y _ _ ex ey => rw [mulVec_add,ex,ey]
    | smul c x _ ex => rw [mulVec_smul,ex]
  obtain ⟨x,mx,hx⟩ := moved
  let y := (ρ (j w)).val *ᵥ x
  have nx : x ≠ 0 := by rintro rfl; exact hx (mulVec_zero _)
  have back (g : W) (hg : ε (j g) ≠ 1) : (ρ (j g)).val *ᵥ y = x := by
    unfold y
    rw [mulVec_mulVec,← Units.val_mul,← map_mul,← map_mul,
      ker _ (by rw [map_mul,map_mul]; exact quadratic_mul hg swap),Units.val_one,one_mulVec]
  have ny : y ≠ 0 := by
    intro eq
    have h := back w swap
    rw [eq,mulVec_zero] at h
    exact nx h.symm
  refine ⟨⟨x,y,nx,ny,Ne.symm hx,?_,?_⟩,mx,stable w x mx⟩
  · intro g h
    rw [ker g h,Units.val_one,one_mulVec,one_mulVec]
    exact ⟨rfl,rfl⟩
  intro g h
  have eq := ker (g*w⁻¹) (by rw [map_mul,map_inv,map_mul,map_inv,quadratic_eq h swap,mul_inv_cancel])
  rw [map_mul,map_inv,map_mul,map_inv,mul_inv_eq_one] at eq
  exact ⟨by rw [eq],back g h⟩

variable [TopologicalSpace G] [CharP k 2]

theorem Sign.permutation (H : AddSubgroup (Fin 2 → k))
    (span : Submodule.span k (H : Set (Fin 2 → k)) = ⊤)
    (stable : ∀ g, ∀ v ∈ H, (ρ (j g)).val *ᵥ v ∈ H)
    (s : Sign (basisChange ρ B) ε)
    (det : ∀ g, (ρ g).val.det = 1)
    (normal : I.Normal) (power : ∀ g ∈ I, ∃ n : ℕ, ρ (j g) ^ (2^n) = 1)
    {w : W} (hw : w ∈ I) (swap : ε (j w) ≠ 1) :
    ∃ P : PermutationPair ρ ε j, P.x ∈ H ∧ P.y ∈ H :=
  permutation_in H span stable (fun _ h => change_identity (s.local_identity det normal power hw swap h))
    swap (fun eq => swap (s.unramified (MonoidHom.mem_ker.mpr eq)))

end
end ACSP.TwoLines
