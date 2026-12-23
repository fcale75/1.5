import ACSP.OddEtaleReduced

/-! # Reduced tensor products over a perfect field of positive characteristic

Split the injective Frobenius on each factor as a semilinear map.
The tensor of these two left inverses undoes Frobenius. -/
namespace ACSP.Inversion.PrimeProduct
open TensorProduct
noncomputable section
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
  (A B : Type) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [IsReduced A] [IsReduced B]

theorem split_frobenius :
    ∃ g : A →ₛₗ[((frobeniusEquiv k p).symm : k →+* k)] A, ∀ a, g (a ^ p) = a := by
  rcases subsingleton_or_nontrivial A with hs | hn
  · exact ⟨0, fun _ => Subsingleton.elim _ _⟩
  have hf := RingHomInvPair.of_ringEquiv (frobeniusEquiv k p)
  have hi := RingHomInvPair.of_ringEquiv_symm (frobeniusEquiv k p)
  have : CharP A p := CharP.of_ringHom_of_ne_zero (algebraMap k A) p (Fact.out : p.Prime).ne_zero
  let f : A →ₛₗ[((frobeniusEquiv k p) : k →+* k)] A :=
    { toFun := frobenius A p
      map_add' := map_add _
      map_smul' := by
        intro c a
        change (c • a) ^ p = (c ^ p) • (a ^ p)
        rw [smul_pow] }
  let e := LinearEquiv.ofInjective f (frobenius_inj A p)
  obtain ⟨r,hr⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  refine ⟨e.symm.toLinearMap.comp r, fun a => ?_⟩
  change e.symm ((r ∘ₗ f.range.subtype) (e a)) = a
  rw [hr]
  exact e.symm_apply_apply a

include p in
theorem reduced_tensor : IsReduced (A ⊗[k] B) := by
  rcases subsingleton_or_nontrivial (A ⊗[k] B) with hs | hn
  · exact (isReduced_iff _).mpr fun _ _ => Subsingleton.elim _ _
  have : CharP (A ⊗[k] B) p := CharP.of_ringHom_of_ne_zero (algebraMap k _) p (Fact.out : p.Prime).ne_zero
  obtain ⟨g,hg⟩ := split_frobenius p k A
  obtain ⟨h,hh⟩ := split_frobenius p k B
  have sq (x : A ⊗[k] B) : TensorProduct.map g h (x ^ p) = x := by
    induction x with
    | tmul a b => rw [Algebra.TensorProduct.tmul_pow, map_tmul, hg, hh]
    | add x y hx hy => rw [add_pow_char_of_commute p (Commute.all x y), map_add, hx, hy]
  rw [isReduced_iff_pow_one_lt p (Fact.out : p.Prime).one_lt]
  intro x hx
  simpa only [hx, map_zero] using (sq x).symm
end
end ACSP.Inversion.PrimeProduct

