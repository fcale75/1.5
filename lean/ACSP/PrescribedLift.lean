import ACSP.ClassLift
import ACSP.InertVanishing
import ACSP.PrescribedProduct

/-!
# Preserving all the residue characters on the lift

Use the full family of translations at every prescribed place,
including the place where the depth is allowed to grow.
-/
namespace ACSP.Balls
open ClassSet Sp.Line Matrix OddDivision
noncomputable section
variable {T A k J G Q : Type} [Group T] [TopologicalSpace T] [Group A] [Field k]
    [Group G] [TopologicalSpace G] {Δ : Subgroup T} {e : T →* A} {Γ U : Subgroup A}
    {S : Q → Finset A} {frob : Q → G} {z : T → k} {x : A → k}

structure Principal (v : J → OddPlace T k Δ) (m : J → ℕ) where
  j : J
  X : Matrix (Fin 2) (Fin 2) (v j).O
  g : SL (v j).P
  lev : (v j).Level (m j) X g

namespace Principal
variable {v : J → OddPlace T k Δ} {m : J → ℕ}

def element (h : Principal v m) : T := (v h.j).i h.g

def value (M : ∀ j, Matrix (Fin 2) (Fin 2) (v j).F) (h : Principal v m) : k :=
  (v h.j).ψ ((M h.j * h.X.map (v h.j).red).trace)

theorem select (H : TraceBasis k Γ U S frob) (ex : Extends e Γ U z x) (nz : z 1 ≠ 0)
    (good : Set Q) (kill : ∀ q ∈ good, neighbors k (S q) x = 0)
    (M : ∀ j, Matrix (Fin 2) (Fin 2) (v j).F)
    (char : ∀ j, (v j).TraceCharacter (m j) (M j) z)
    (norm : ∀ h : Principal v m, e h.element ∈ Subgroup.normalizer (U : Set A))
    (lam : H.I → Principal v m → order H.K)
    (joint : H.Joint (fun h => e h.element) lam) :
    ∃ i : H.I, (∀ q ∈ good, H.σ (H.trace i q) = 0) ∧
      ∀ h : Principal v m, H.σ (lam i h) = value M h :=
  H.select ex nz good kill (fun h => e h.element) norm lam joint (value M)
    (fun h => ex.character (norm h) (char h.j h.X h.g h.lev))

end Principal

variable [CharP k 2] [IsAlgClosed k] [TopologicalSpace A] [IsTopologicalGroup A]
    {P : Type} [Field P] [TopologicalSpace P] [IsTopologicalRing P]
    {i : SL P →* T} {ψ : P → kˣ}

theorem inert_comparison (H : TraceBasis k Γ U S frob) (q : Q)
    (D : Sp.CharacterData ψ) [IsLocalRing D.O] (C : SplitCoordinate e i D.O)
    (ap : Approximation e i Δ Γ) (ex : Extends e Γ U z x)
    (op : IsOpen (U : Set A)) (cont : Continuous (fun r : P => e (i (n r))))
    (level : ∀ u ∈ U, Even (C.ord u)) (spec : EvenSpectrum i ψ D.O z)
    {m : ℕ} (mk : (m:k) ≠ 0)
    (lim : Filter.Tendsto (fun j : ℕ => (m:P)^j) Filter.atTop (nhds 0))
    (odd : ∀ h ∈ S q, ¬Even (C.ord h)) (even : ∀ r, r ≠ q → ∀ h ∈ S r, Even (C.ord h))
    (v : OddPlace T k Δ) {b : ℕ} {M : Matrix (Fin 2) (Fin 2) v.F}
    (reg : SplitRegular M) (char : v.TraceCharacter b M z)
    (norm : ∀ X g, v.Level b X g → e (v.i g) ∈ Subgroup.normalizer (U : Set A))
    (apart : ∀ d ∈ S q, ∀ g, Commute d (e (v.i g))) :
    neighbors k (S q) x = 0 := by
  obtain ⟨r,ne,eq⟩ := H.matching ex q
  exact inert_vanishing D C ap ex op cont level spec mk lim odd (even r ne) eq
    v reg char norm apart

end
end ACSP.Balls
