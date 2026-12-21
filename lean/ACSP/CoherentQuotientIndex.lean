import ACSP.CoherentEulerIso
import ACSP.SymmetricClassDescent
import ACSP.IndexDilation

/-! # Coherent Euler characteristics and Mumford's index on the quotient

For an étale quotient f of the polarized power T, a class H on Z is
ample if its pullback is a positive multiple of the product polarization.
The index theorem is used on Z with the Euler polynomial of L+tH on Z.
No comparison of indices under the isogeny is an input. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
noncomputable section
variable {k I Pic R B : Type} [Field k] [Fintype I] [DecidableEq I]
    [AddCommGroup Pic] [Ring R] [AddCommGroup B] {incl : Matrix I I ℤ →+* R}
    {T Z : Over (Spec (CommRingCat.of k))}
    (D : PowerRR incl Pic) (P : PicardSystem T.left Pic) (Q : PicardSystem Z.left B)
local notation "dimT" => Fintype.card I
set_option maxHeartbeats 2000000

def lineFinite (Z : Over (Spec (CommRingCat.of k))) : Prop :=
  ∀ L : Z.left.Modules, locallyFreeOne L → ∀ n, FiniteDimensional k (sheafGroup Z.hom L n)

structure CoherentIndex (T Z : Over (Spec (CommRingCat.of k)))
    (D : PowerRR incl Pic) (P : PicardSystem T.left Pic) (Q : PicardSystem Z.left B) where
  finite : lineFinite Z
  characteristic : ∀ a, D.χ a = coherentEuler T.hom dimT (P.rep a)
  polynomial : ∀ a, ∃ p : Polynomial ℝ, ∀ t : ℕ,
    p.eval (t:ℝ) = (coherentEuler T.hom dimT (P.rep (t • D.principal + a)) : ℝ)
  degree : (T ⟶ Z) → ℕ
  positive : ∀ (f : T ⟶ Z), IsFinite f.left → Etale f.left → Surjective f.left → 0 < degree f
  scale : ∀ (f : T ⟶ Z), IsFinite f.left → Etale f.left → Surjective f.left → ∀ b,
    coherentEuler T.hom dimT (P.rep (Q.pullClass P f.left b)) =
      (degree f : ℤ) * coherentEuler Z.hom dimT (Q.rep b)
  index : ∀ (f : T ⟶ Z), IsFinite f.left → Etale f.left → Surjective f.left →
    ∀ h : B, (∃ m : ℕ, 0 < m ∧ Q.pullClass P f.left h = m • D.principal) →
    ∀ b : B, ∀ p : Polynomial ℝ, (∀ t : ℕ,
      p.eval (t:ℝ) = (coherentEuler Z.hom dimT (Q.rep (t • h + b)) : ℝ)) →
    p.eval 0 ≠ 0 → ∀ n : ℕ, n ≠ positiveRoots p →
      Subsingleton (sheafCohomology (Q.rep b) n)

namespace CoherentIndex
variable {D P Q} (H : CoherentIndex T Z D P Q)

include H in
theorem upstairs (a : Pic) :
    ∃ p : Polynomial ℝ, ∀ t : ℕ, p.eval (t:ℝ) = (D.χ (t • D.principal + a) : ℝ) := by
  obtain ⟨p,h⟩ := H.polynomial a
  exact ⟨p,fun t => by rw [H.characteristic,h]⟩

theorem pull_euler (f : T ⟶ Z) (fin : IsFinite f.left) (et : Etale f.left)
    (sur : Surjective f.left) (b : B) :
    D.χ (Q.pullClass P f.left b) = (H.degree f : ℤ) * coherentEuler Z.hom dimT (Q.rep b) :=
  (H.characteristic _).trans (H.scale f fin et sur b)

include H in
theorem index_pull (f : T ⟶ Z) (fin : IsFinite f.left) (et : Etale f.left)
    (sur : Surjective f.left) (b h : B) (m : ℕ) (hm : 0 < m)
    (pull : Q.pullClass P f.left h = m • D.principal) (p : Polynomial ℝ)
    (eval : ∀ t : ℕ, p.eval (t:ℝ) = (D.χ (t • D.principal + Q.pullClass P f.left b) : ℝ))
    (nz : p.eval 0 ≠ 0) (n : ℕ) (ne : n ≠ positiveRoots p) :
    Subsingleton (sheafCohomology (Q.rep b) n) := by
  have hd := H.positive f fin et sur
  refine H.index f fin et sur h ⟨m,hm,pull⟩ b (quotientPolynomial p m (H.degree f)) ?_ ?_ n ?_
  · intro t
    apply quotient_eval p hd
    rw [eval,← H.pull_euler f fin et sur,map_add,map_nsmul,pull,← mul_smul,mul_comm t m]
  · have pos : (H.degree f : ℝ) ≠ 0 := by positivity
    simp only [quotientPolynomial,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,
      Polynomial.eval_X,mul_zero]
    exact mul_ne_zero (inv_ne_zero pos) nz
  · rwa [quotient_index p hm hd]

end CoherentIndex
end
end ACSP.Inversion.ProjectivePair.Cech
