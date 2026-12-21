import ACSP.OddEtaleReduced

/-! # Reduced tensor products over a perfect field of characteristic two

Split the injective Frobenius on each factor as a semilinear map.
The tensor of these two left inverses undoes squaring. -/
namespace ACSP.Inversion.SquareZero
open TensorProduct
noncomputable section
variable (k : Type) [Field k] [CharP k 2] [PerfectRing k 2]
  (A B : Type) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [IsReduced A] [IsReduced B]

theorem undo_square :
    ∃ g : A →ₛₗ[((frobeniusEquiv k 2).symm : k →+* k)] A, ∀ a, g (a ^ 2) = a := by
  rcases subsingleton_or_nontrivial A with hs | hn
  · exact ⟨0, fun _ => Subsingleton.elim _ _⟩
  have hf := RingHomInvPair.of_ringEquiv (frobeniusEquiv k 2)
  have hi := RingHomInvPair.of_ringEquiv_symm (frobeniusEquiv k 2)
  have : CharP A 2 := CharP.of_ringHom_of_ne_zero (algebraMap k A) 2 (by decide)
  let f : A →ₛₗ[((frobeniusEquiv k 2) : k →+* k)] A :=
    { toFun := frobenius A 2
      map_add' := map_add _
      map_smul' := by
        intro c a
        change (c • a) ^ 2 = (c ^ 2) • (a ^ 2)
        rw [smul_pow] }
  let e := LinearEquiv.ofInjective f (frobenius_inj A 2)
  obtain ⟨r,hr⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  refine ⟨e.symm.toLinearMap.comp r, fun a => ?_⟩
  change e.symm ((r ∘ₗ f.range.subtype) (e a)) = a
  rw [hr]
  exact e.symm_apply_apply a

theorem reduced_tensor : IsReduced (A ⊗[k] B) := by
  rcases subsingleton_or_nontrivial (A ⊗[k] B) with hs | hn
  · exact (isReduced_iff _).mpr fun _ _ => Subsingleton.elim _ _
  have : CharP (A ⊗[k] B) 2 := CharP.of_ringHom_of_ne_zero (algebraMap k _) 2 (by decide)
  obtain ⟨g,hg⟩ := undo_square k A
  obtain ⟨h,hh⟩ := undo_square k B
  have sq (x : A ⊗[k] B) : TensorProduct.map g h (x ^ 2) = x := by
    induction x with
    | tmul a b => rw [Algebra.TensorProduct.tmul_pow, map_tmul, hg, hh]
    | add x y hx hy => rw [add_pow_char_of_commute 2 (Commute.all x y), map_add, hx, hy]
  rw [isReduced_iff_pow_one_lt 2 (by decide)]
  intro x hx
  simpa only [hx, map_zero] using (sq x).symm
end
end ACSP.Inversion.SquareZero
