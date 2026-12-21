import ACSP.PeriodConjugation
import ACSP.PeriodFiltration

/-! # Recovering filtered maps from semistable period matrices

The scalar inputs are the Galois invariants of each component and
the intersection of filtration zero with the Frobenius and logarithmic
invariants. The latter assertion is used entry by entry. -/
namespace ACSP.TwoLines.Period
open Matrix OddDivision FiniteIdeles
open scoped Matrix
noncomputable section
local notation "L" => PadicAlgCl 2
variable {K I J : Type} [Field K] {π : Galois K →* GL (Fin 2) (PadicAlgCl 2)}
    {D : Filtered (PadicAlgCl 2) I J}

structure Matrices (π : Galois K →* GL (Fin 2) L) (D : Filtered L I J) where
  C : I → Type
  [ring : ∀ i, CommRing (C i)]
  [alg : ∀ i, Algebra L (C i)]
  [nontrivial : ∀ i, Nontrivial (C i)]
  t : ∀ i, (C i)ˣ
  p : ∀ i, GL (Fin 2) (C i)
  frob : ∀ i, C i →ₐ[L] C (D.s i)
  shift : ∀ i, C i →ₐ[L] C i
  act : ∀ i, Galois K → C i →ₐ[L] C i
  plus : ∀ j, Subalgebra L (C (D.base j))
  frob_t : ∀ i, frob i (t i).val = (t (D.s i)).val * algebraMap L (C (D.s i)) 2
  frob_p : ∀ i, (p (D.s i)).val =
    extend (C (D.s i)) (D.φ i).val * send (frob i) (p i).val
  shift_t : ∀ i, shift i (t i).val = (t i).val
  shift_p : ∀ i, (p i).val = extend (C i) (1 + D.N i) * send (shift i) (p i).val
  act_t : ∀ i g, act i g ((t i)⁻¹).val =
    ((t i)⁻¹).val * algebraMap L (C i) ((cyclo₂ K g)⁻¹).val
  act_p : ∀ i g, ((p i)⁻¹).val = extend (C i) (π g).val * send (act i g) ((p i)⁻¹).val
  filtration : ∀ j, Adapted (plus j) (t (D.base j)) (p (D.base j)) (D.Fil j 1)
  fixed : ∀ i (x : C i), (∀ g, act i g x = x) → ∃ a : L, algebraMap L (C i) a = x
  fundamental : ∀ x : ∀ i, C i, (∀ i, frob i (x i) = x (D.s i)) →
    (∀ i, shift i (x i) = x i) → (∀ j, x (D.base j) ∈ plus j) →
    ∃ a : L, ∀ i, algebraMap L (C i) a = x i

attribute [local instance] Matrices.ring Matrices.alg Matrices.nontrivial

namespace Matrices
variable (P : Matrices π D)

def forward (n : ℕ) (T : I → Two L) (i : I) : Two (P.C i) :=
  transport (P.p i) (P.t i) n (T i)

def backward (n : ℕ) (A : Two L) (i : I) : Two (P.C i) :=
  transport (P.p i)⁻¹ (P.t i)⁻¹ n A

theorem from_filtered {n : ℕ} {T : I → Two L} (h : D.Morphism n T) :
    ∃ A : Two L, ∀ i, extend (P.C i) A = P.forward n T i := by
  have f (i) : send (P.frob i) (P.forward n T i) = P.forward n T (D.s i) :=
    transport_change _ _ _ _ _ _ _ (P.frob_t i) (P.frob_p i) (h.1 i)
  have s (i) : send (P.shift i) (P.forward n T i) = P.forward n T i :=
    transport_log _ _ _ _ (P.shift_t i) (P.shift_p i) (h.2.1 i) n
  have a (j) : integral (P.plus j) (P.forward n T (D.base j)) := by
    apply (P.filtration j).integral_transport
    intro z v hv
    simpa only [z,Nat.cast_zero,sub_zero] using h.2.2 j 1 v hv
  choose A hA using fun r c => P.fundamental (fun i => P.forward n T i r c)
    (fun i => congrArg (fun M => M r c) (f i))
    (fun i => congrArg (fun M => M r c) (s i)) (fun j => a j r c)
  exact ⟨Matrix.of A,fun i => Matrix.ext fun r c => hA r c i⟩

theorem fixed_iff (i : I) (n : ℕ) (A : Two L) :
    (∀ g, send (P.act i g) (P.backward n A i) = P.backward n A i) ↔ TateMap π n A :=
  forall_congr' fun g => transport_invariant_iff _ _ _ _ _ (P.act_t i g) (P.act_p i g) n A

theorem from_galois {n : ℕ} {A : Two L} (h : TateMap π n A) :
    ∃ T : I → Two L, ∀ i, extend (P.C i) (T i) = P.backward n A i := by
  choose T hT using fun i r c => P.fixed i (P.backward n A i r c)
    (fun g => congrArg (fun M => M r c) ((P.fixed_iff i n A).mpr h g))
  exact ⟨fun i => Matrix.of (T i),fun i => Matrix.ext (hT i)⟩

end Matrices
end
end ACSP.TwoLines.Period
