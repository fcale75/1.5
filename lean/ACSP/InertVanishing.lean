import ACSP.InertNeighbor
import ACSP.ExtendedCharacter
import ACSP.RegularShear

/-!
# Vanishing of a neighbor sum at a good inert place

The comparison prime enters only through the equality of two
neighbor sums with opposite determinant parity at the inert place.
A single prescribed split place is enough to exclude norm functions.
-/
namespace ACSP.Balls
open Sp.Line ClassSet Filter Topology Matrix
noncomputable section
variable {P A T k : Type} [Field P] [Group A] [Group T] [Field k] [IsAlgClosed k]
    [TopologicalSpace T] [TopologicalSpace A] [IsTopologicalGroup A]
    [TopologicalSpace P] [IsTopologicalRing P] {Δ : Subgroup T}
    {e : T →* A} {i : SL P →* T} {Γ U : Subgroup A}
    {z : T → k} {x : A → k} {ψ : P → kˣ}

theorem inert_vanishing (D : Sp.CharacterData ψ)
    [IsLocalRing D.O] (C : SplitCoordinate e i D.O)
    (ap : Approximation e i Δ Γ) (ex : Extends e Γ U z x)
    (op : IsOpen (U : Set A)) (cont : Continuous (fun r : P => e (i (n r))))
    (level : ∀ u ∈ U, Even (C.ord u)) (spec : EvenSpectrum i ψ D.O z)
    {m : ℕ} (mk : (m:k) ≠ 0) (lim : Tendsto (fun j : ℕ => (m:P)^j) atTop (𝓝 0))
    {S R : Finset A} (odd : ∀ h ∈ S, ¬Even (C.ord h)) (even : ∀ h ∈ R, Even (C.ord h))
    (same : neighbors k S x = neighbors k R x)
    (v : OddPlace T k Δ) {b : ℕ} {M : Matrix (Fin 2) (Fin 2) v.F}
    (reg : SplitRegular M) (char : v.TraceCharacter b M z)
    (norm : ∀ X g, v.Level b X g → e (v.i g) ∈ Subgroup.normalizer (U : Set A))
    (apart : ∀ d ∈ S, ∀ g, Commute d (e (v.i g))) :
    neighbors k S x = 0 := by
  obtain ⟨X,g,hg,ne⟩ := v.detected reg b
  exact ex.kill (norm X g hg) (char X g hg) (fun h => ne (Units.ext h))
    (fun d hd => (apart d hd g).eq)
    (C.norm_function D ap ex op cont level spec mk lim odd even same _)

end
end ACSP.Balls
