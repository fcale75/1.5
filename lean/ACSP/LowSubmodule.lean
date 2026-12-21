import ACSP.MatrixCharacter
import ACSP.RankBound

/-!
# Passing the rank bound to the selected representation

Proposition 4.6 used frequencies in the ambient representation. Exactness
for inclusions allows us to use the selected submodule by itself in
Lemma 4.7. Only smooth characters need to be parametrized.
-/
namespace ACSP.Shear
open Matrix Frequency Filter Topology

variable {P k G H V C : Type*} [Field P] [Field k] [Group G] [Group H]
    [AddCommGroup V] [Module k V] {ψ : P → kˣ}
    (ρ : G →* V ≃ₗ[k] V) (W : Submodule k V)
    (stable : ∀ g y, y ∈ W → ρ g y ∈ W)

include stable in
theorem map_eq (g : G) : W.map (ρ g).toLinearMap = W := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact stable g x hx
  · intro x hx
    refine ⟨ρ g⁻¹ x,stable _ x hx,?_⟩
    change ρ g (ρ g⁻¹ x) = x
    rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]
    rfl

def restrict (stable : ∀ g y, y ∈ W → ρ g y ∈ W) : G →* W ≃ₗ[k] W where
  toFun g := (ρ g).ofSubmodules W W (map_eq ρ W stable g)
  map_one' := by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    change ρ 1 x.val = x.val
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    change ρ (g*h) x.val = ρ g (ρ h x.val)
    rw [map_mul,LinearEquiv.mul_apply]

variable [IsAlgClosed k]

include stable in
theorem low_submodule [TopologicalSpace H] (i : H →* G) (A : Pairing H ψ)
    (comm : ∀ a b : H, Commute (ρ (i a)) (ρ (i b)))
    (per : LocalPeriods (ρ.comp i))
    (smooth : ∀ x : V, IsLocallyConstant (fun a => ρ (i a) x))
    (dual : ∀ χ : H →* kˣ, IsLocallyConstant χ → ∃ M : Mat P, M.IsSymm ∧ χ = A.char M)
    (rank : ∀ x ∈ W, ∀ M : Mat P, M.IsSymm →
      Occurs (ρ.comp i) (A.char M) x → M.rank ≤ 1) :
    Low ((restrict ρ W stable).comp i) A := by
  intro χ x freq
  have occ : Occurs (ρ.comp i) χ x.val :=
    (exact_inclusion _ comm per ((restrict ρ W stable).comp i)
      W.subtype Subtype.val_injective (fun _ _ => rfl) χ x).mp freq
  obtain ⟨M,sym,rfl⟩ := dual χ (smooth_of_occurs _ occ (smooth x.val))
  exact ⟨M,sym,rank _ x.property M sym occ,rfl⟩

def point (c : P) (u : Fin 3 → P) : Mat P := of (fun i j => c * u i * u j)

/-- Nonzero rank-one frequencies detect all vectors, provided the
shear group has no nonzero fixed vector. -/
theorem nonzero_frequency (A : Pairing G ψ) (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (onto : ∀ g, ∃ B : Mat P, B.IsSymm ∧ A.shear B = g)
    (comm : ∀ a b, Commute (ρ a) (ρ b)) (per : LocalPeriods ρ) (low : Low ρ A)
    (fixed : ∀ x : V, (∀ a : G, ρ a x = x) → x = 0)
    (c : C → P) (reps : ∀ a : P, a ≠ 0 → ∃ l u, u ≠ 0 ∧ a = c l * u^2)
    (x : V) (nz : x ≠ 0) :
    ∃ l, ∃ u : Fin 3 → P, u ≠ 0 ∧ Occurs ρ (A.char (point (c l) u)) x := by
  obtain ⟨a,move⟩ := not_forall.mp (mt (fixed x) nz)
  obtain ⟨χ,freq,ne⟩ := detects_motion ρ comm per x a move
  obtain ⟨M,sym,rank,rfl⟩ := low χ x freq
  have nm : M ≠ 0 := by
    intro h
    obtain ⟨B,hB,rfl⟩ := onto a
    exact ne (by rw [A.formula _ _ hB,h,Matrix.zero_mul,trace_zero,Duality.zero add])
  obtain ⟨l,u,nu,eq⟩ := rank_one rank sym nm c reps
  have same : M = point (c l) u := Matrix.ext eq
  exact ⟨l,u,nu,same ▸ freq⟩

end ACSP.Shear
