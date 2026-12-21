import ACSP.WeilOrbit

/-!
# A normalized vector fixed by the transformed lattice

Sum the distinct members of the orbit. Every operator from the
transformed lattice permutes the terms. At the origin opposite
terms cancel in characteristic two and the integral ball contributes
one. This normalization does not use any square roots of measures.
-/
namespace ACSP.Sp.Parameter
open Matrix Weil
noncomputable section
variable {k I P : Type} [Field k] [NontriviallyNormedField P] [CharZero P]
    [Fintype I] [DecidableEq I] {ψ : Multiplicative P →* kˣ}
    {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {O : Subring P} {φ : Test k I P}

omit [CharZero P] in
theorem reflect_twisted (g : GroupSp I P) (m : Vec I P) (y : Test k I P) :
    reflect (translated lc g m y) = translated lc g (-m) (reflect y) := by
  have h := reflect_op (lc := lc) (act g (-m)) 0 y
  rw [show act g (-m) = -act g m from mulVec_neg _ _,neg_neg] at h
  exact h.trans (by rw [translated,show act g (-m) = -act g m from mulVec_neg _ _])

omit [Fintype I] [DecidableEq I] [CharZero P] in
theorem reflect_twice (f : Test k I P) : reflect (reflect f) = f := by
  apply Subtype.ext
  funext x
  rw [reflect_val,reflect_val,neg_neg]

omit [Fintype I] [DecidableEq I] [CharZero P] in
theorem sum_stable {S : Finset (Test k I P)} (T : Test k I P →ₗ[k] Test k I P)
    (stable : ∀ f ∈ S, T f ∈ S) (inj : Function.Injective T) :
    T (∑ f ∈ S, f) = ∑ f ∈ S, f := by
  rw [map_sum]
  refine Finset.sum_bij (fun f _ => T f) stable (fun _ _ _ _ eq => inj eq) ?_ (fun _ _ => rfl)
  have h : Function.Surjective (fun f : S => (⟨T f,stable f f.property⟩ : S)) :=
    Finite.surjective_of_injective (by
      intro a b e
      exact Subtype.ext (inj (congrArg Subtype.val e)))
  intro f hf
  obtain ⟨y,hy⟩ := h ⟨f,hf⟩
  exact ⟨y,y.property,congrArg Subtype.val hy⟩

variable [CharP k 2]

theorem transformed_ball (ball : Ball O φ) (i : I) (sd : SelfDual O ψ)
    (half : (2:P)⁻¹ ∈ O) (lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a)))
    (g : GroupSp I P) :
    ∃ y : Test k I P, Theta.Fixed (lattice O) (translated lc g) y ∧
      reflect y = y ∧ y.val 0 = 1 := by
  classical
  let S := (ball.finite_orbit i sd half lc g).toFinset
  have mem (f : Test k I P) : f ∈ S ↔ ∃ m : lattice O (I := I), translated lc g m.val φ = f :=
    Set.Finite.mem_toFinset _
  have center : φ ∈ S := (mem φ).mpr ⟨⟨0,fun _ => O.zero_mem⟩,(translated_law lc g).zero φ⟩
  have even : reflect φ = φ := Subtype.ext (funext fun x =>
    (reflect_val φ x).trans (ball.reflect x))
  have rev (f : Test k I P) (hf : f ∈ S) : reflect f ∈ S := by
    obtain ⟨m,rfl⟩ := (mem f).mp hf
    refine (mem _).mpr ⟨⟨-m.val,fun j => O.neg_mem (m.property j)⟩,?_⟩
    rw [reflect_twisted,even]
  have only (f : Test k I P) (hf : f ∈ S) (h : reflect f = f) : f = φ := by
    obtain ⟨m,rfl⟩ := (mem f).mp hf
    rw [reflect_twisted,even,translated,translated,
      show act g (-m.val) = -act g m.val from mulVec_neg _ _] at h
    exact ball.unique_reflected sd half _ h
  refine ⟨∑ f ∈ S, f,?_,sum_stable reflect rev (Function.LeftInverse.injective reflect_twice),?_⟩
  · intro m hm
    apply sum_stable (translated lc g m).toLinearMap _ (translated lc g m).injective
    intro f hf
    obtain ⟨n,rfl⟩ := (mem f).mp hf
    refine (mem _).mpr ⟨⟨m+n.val,fun j => O.add_mem (hm j) (n.property j)⟩,?_⟩
    rw [LinearEquiv.coe_coe,(translated_law lc g).mul,ball.trivial sd half lc hm n.property,
      Units.val_one,one_smul]
  let ev : Test k I P →ₗ[k] k := (LinearMap.proj 0).comp (testFunctions _ _).subtype
  change ev _ = 1
  rw [map_sum,← Finset.add_sum_erase S ev center,show ev φ = 1 from ball.one]
  suffices h : ∑ f ∈ S.erase φ, ev f = 0 by rw [h,add_zero]
  apply Finset.sum_involution (fun f _ => reflect f)
  · intro f _
    change f.val 0 + (reflect f).val 0 = 0
    rw [reflect_val,neg_zero,CharTwo.add_self_eq_zero]
  · intro f hf _ eq
    exact (Finset.mem_erase.mp hf).1 (only f (Finset.mem_erase.mp hf).2 eq)
  · exact fun f _ => reflect_twice f
  · intro f hf
    obtain ⟨ne,hf⟩ := Finset.mem_erase.mp hf
    exact Finset.mem_erase.mpr ⟨fun e => ne (by rw [← reflect_twice f,e,even]),rev f hf⟩

end
end ACSP.Sp.Parameter
