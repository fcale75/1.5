import ACSP.ClassSystems
import ACSP.WildTwist
import ACSP.DivisionDepth

/-!
# Classical inputs for the division-place argument

One simultaneous eigenbasis of quaternionic forms suffices at each
level. Jacquet–Langlands and Galois compatibility supply the traces.
Compatibility with depth is needed only for twists trivial on wild
inertia. The determinant twist and restriction to the norm-one group
are proved here.
-/
namespace ACSP.ClassSet
open Module Hecke OddDivision DoubleCoset
noncomputable section
variable {k A G T D N : Type} [NormedDivisionRing D] [CommGroup N] [TopologicalSpace A] [Field k] [Group A] [Group G] [Group T]
    {j : Dˣ →* A} {ν : A →* N} {e : T →* A} {i : G →* T} {u : T} {Γ U : Subgroup A} {ε : A → Bool}

structure ClassicalInput (k : Type) [Field k] (e : T →* A) (i : G →* T)
    (u : T) (j : Dˣ →* A) (ν : A →* N) (Γ U : Subgroup A) (ε : A → Bool) where
  finite : Finite (Classes Γ U)
  normalizes : e u ∈ Subgroup.normalizer (U : Set A)
  Q : Type
  a : Q → A
  S : Q → Finset A
  mem : ∀ q, ∀ d ∈ S q, d ∈ doubleCoset (a q) U U
  unique : ∀ q, ∀ x ∈ doubleCoset (a q) U U, ∃! y, y ∈ S q ∧ y⁻¹*x ∈ U
  away : ∀ q, ∀ d ∈ S q, d*e u = e u*d
  awayP : ∀ q g, ∀ d ∈ S q, d*e (i g) = e (i g)*d
  K : Type
  [field : NormedField K]
  [ultra : IsUltrametricDist K]
  [zero : CharZero K]
  σ : order K →+* k
  surj : Function.Surjective σ
  I : Type
  P : GaloisFamily K I Q
  sign : ∀ q, ∀ d ∈ S q, ε d = P.sign q
  B : Basis I K (Classes Γ U → K)
  eigen : ∀ l q, hecke K Γ U (S q) (B l) = (P.eig l q).val • B l
  depth : ∀ l n, P.wild ≤ (P.determinantTwist l n).ker →
    B l ∘ mk Γ U ∈ twistedDepth j (ν.comp j) (principalUnits D) K

attribute [instance] ClassicalInput.field ClassicalInput.ultra ClassicalInput.zero

theorem ClassicalInput.fixed [CharP k 2] (C : ClassicalInput k e i u j ν Γ U ε)
    {d : Dˣ} (hd : d ∈ principalUnits D) (eq : j d = e u) (norm : ν (e u) = 1)
    {l : C.I} (sc : C.P.Scalar l) : translate C.K Γ U (e u) (C.B l) = C.B l := by
  obtain ⟨n,hn⟩ := C.P.trivial_twist C.σ sc
  have nd : (ν.comp j) d = 1 := by rw [MonoidHom.comp_apply,eq,norm]
  rw [← eq]
  exact division_translate hd nd (C.depth l n hn)

theorem ClassicalInput.arithmetic [CharP k 2] (C : ClassicalInput k e i u j ν Γ U ε)
    {d : Dˣ} (hd : d ∈ principalUnits D) (eq : j d = e u) (norm : ν (e u) = 1) :
    Arithmetic k e i u Γ U ε := by
  classical
  have _ := fraction C.K
  have _ := C.finite
  have fi := Module.Finite.finite_basis C.B
  have reps (q) := Representatives.of_double_coset (C.a q) (C.mem q) (C.unique q)
  obtain ⟨B,b,hb,rescale⟩ := integral_basis C.B (order C.K)
  have eigen (l q) := rescale l _ _ (C.eigen l q)
  have fixed (l) (sc : C.P.Scalar l) : translate C.K Γ U (e u) (B l) = B l := by
    simpa only [one_smul] using rescale l (translate C.K Γ U (e u)) 1
      (by rw [one_smul]; exact C.fixed hd eq norm sc)
  let D := systems C.P C.σ C.S reps B eigen
  exact ⟨order C.K,C.K,Classes Γ U → order C.K,C.Q,C.I,C.P.wild,
    _,inferInstance,_,_,fraction C.K,_,_,fi,_,_,C.σ,reduce C.σ Γ U,C.S,C.P.sign,D,translate (order C.K) Γ U (e u),b,
    lift C.σ C.surj,reduce_translate C.σ C.normalizes,
    ClassSet.depth C.P C.σ C.S reps B eigen C.normalizes C.away fixed,
    C.away,C.awayP,C.sign,dual B b hb,C.P.all_precisions D rfl⟩

end
end ACSP.ClassSet
