import ACSP.NeighborParity
import ACSP.IntegralPair
import ACSP.BallIwasawa

/-!
# A common neighbor sum is a norm function

All its upper unipotent translates agree, even after a right
translation by the Weyl element. Thus both root subgroups fix
the sum. The last step uses strong approximation at this place.
-/
namespace ACSP.Balls
open ClassSet Sp.Line Multiplicative Frequency Filter Topology
noncomputable section
variable {P A T k : Type} [Field P] [Group A] [Group T] [Field k]
    {e : T →* A} {i : SL P →* T} {O : Subring P} {Γ U : Subgroup A}
    {z : T → k} {x : A → k} {ψ : P → kˣ} [IsLocalRing O]

theorem fixed_by_roots (j : SL P →* A) (val : ∀ x : P, x ∈ O ∨ x⁻¹ ∈ O)
    (fix : ∀ a g r, x (a * j (n r) * j g) = x (a * j g)) (g : SL P) :
    action k j g x = x := by
  let H := (periods x).comap j
  have up (r : P) : n r ∈ H := by
    intro a
    simpa using fix a 1 r
  have lo (r : P) : nOpp r ∈ H := by
    intro a
    let w := swapAt (1:Pˣ)
    have e : w * nOpp r = n (-r) * w := by simpa [w] using lower_swap (1:Pˣ) r
    change x (a * j (nOpp r)) = x a
    have h := fix (a*(j w)⁻¹) w (-r)
    rw [mul_assoc,← map_mul,← e,map_mul,← mul_assoc] at h
    simpa using h
  have int := generate_integral O H (fun r _ => up r) (fun r _ => lo r)
  have hw : weyl P ∈ H := int (by
    intro r s
    fin_cases r <;> fin_cases s <;> simp [weyl])
  obtain ⟨h,hi,hg⟩ := upper_by_integral val g
  obtain ⟨r,t,eq⟩ := upper_triangular hg
  have d : diag t * weyl P ∈ H := by
    rw [← weyl_word]
    exact H.mul_mem (H.mul_mem (up _) (lo _)) (up _)
  have hd : diag t ∈ H := by simpa using H.mul_mem d (H.inv_mem hw)
  have gh : g*h ∈ H := by rw [eq]; exact H.mul_mem (up _) hd
  have mem : g ∈ H := by simpa using H.mul_mem gh (H.inv_mem (int hi))
  exact funext fun a => mem a

variable [TopologicalSpace T] [TopologicalSpace A] [IsTopologicalGroup A]
    [TopologicalSpace P] [IsTopologicalRing P] {Δ : Subgroup T}

theorem SplitCoordinate.norm_function [IsAlgClosed k] (D : Sp.CharacterData ψ)
    [IsLocalRing D.O] (C : SplitCoordinate e i D.O)
    (ap : Approximation e i Δ Γ) (ex : Extends e Γ U z x)
    (op : IsOpen (U : Set A)) (cont : Continuous (fun r : P => e (i (n r))))
    (level : ∀ u ∈ U, Even (C.ord u)) (spec : EvenSpectrum i ψ D.O z)
    {m : ℕ} (mk : (m:k) ≠ 0) (lim : Tendsto (fun j : ℕ => (m:P)^j) atTop (𝓝 0))
    {S R : Finset A} (odd : ∀ h ∈ S, ¬Even (C.ord h)) (even : ∀ h ∈ R, Even (C.ord h))
    (same : neighbors k S x = neighbors k R x) (u : T) :
    right k (e u) (neighbors k S x) = neighbors k S x :=
  fixed_away ap ex op S (fixed_by_roots _ D.valuation
    (C.along_fixed D ap ex op cont level spec mk lim odd even same)) u

end
end ACSP.Balls
