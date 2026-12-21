import ACSP.WeilNormalized

/-!
# Nonvanishing of the orbit sum in arbitrary characteristic

Two terms with the same lattice character differ by translation by
an element of the intersection of the two lattices. The phase is
then trivial. Thus distinct terms are independent.
-/
namespace ACSP.Sp.Parameter
open Matrix Weil
noncomputable section
variable {k I P : Type} [Field k] [NontriviallyNormedField P] [CharZero P]
    [Fintype I] [DecidableEq I] {ψ : Multiplicative P →* kˣ}
    {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {O : Subring P} {φ : Test k I P}

namespace Datum
variable (D : Datum O lc φ)
include D

theorem independent (g : GroupSp I P) (S : Finset (Test k I P))
    (mem : ∀ f ∈ S, ∃ m : lattice O (I := I), translated lc g m.val φ = f) :
    LinearIndependent k (fun i : S => i.val) := by
  choose r hr using fun f : S => mem f f.property
  let a := fun i : S => act g (r i).val
  have f := D.sd.fixed lc D.half D.ball
  have inj : Function.Injective (fun i => Theta.weight (phase ψ) (lattice O) (a i)) := by
    intro i j h
    have d := D.sd.separates (a i) (a j) h
    have v := Theta.proportional (law lc) f d
    have diff : a i - a j = act g ((r i).val - (r j).val) := (mulVec_sub _ _ _).symm
    have z : phase ψ (a j) (a i - a j) = 1 := by
      rw [diff,show a j = act g (r j).val from rfl,phase,preserved]
      exact D.ball.trivial D.sd D.half lc (r j).property
        (fun l => O.sub_mem ((r i).property l) ((r j).property l))
    rw [z,Units.val_one,one_smul] at v
    exact Subtype.ext ((hr i).symm.trans (v.symm.trans (hr j)))
  have eq : (fun i : S => op lc (a i) φ) = fun i : S => i.val := funext hr
  rw [← eq]
  exact Theta.independent (law lc) f (fun h => zero_ne_one (h ▸ D.ball.one)) a inj

theorem fixed_nonzero (i : I) (g : GroupSp I P) :
    ∃ y : Test k I P, Theta.Fixed (lattice O) (translated lc g) y ∧ y ≠ 0 := by
  classical
  let S := (D.ball.finite_orbit i D.sd D.half lc g).toFinset
  have mem (f : Test k I P) : f ∈ S ↔ ∃ m : lattice O (I := I), translated lc g m.val φ = f :=
    Set.Finite.mem_toFinset _
  have center : φ ∈ S := (mem φ).mpr ⟨⟨0,fun _ => O.zero_mem⟩,(translated_law lc g).zero φ⟩
  refine ⟨∑ f ∈ S, f,?_,?_⟩
  · intro m hm
    apply sum_stable (translated lc g m).toLinearMap _ (translated lc g m).injective
    intro f hf
    obtain ⟨n,rfl⟩ := (mem f).mp hf
    refine (mem _).mpr ⟨⟨m+n.val,fun j => O.add_mem (hm j) (n.property j)⟩,?_⟩
    rw [LinearEquiv.coe_coe,(translated_law lc g).mul,D.ball.trivial D.sd D.half lc hm n.property,
      Units.val_one,one_smul]
  intro z
  have lin := D.independent g S (fun f => (mem f).mp)
  have h : ∑ f ∈ S.attach, (1:k) • f.val = 0 := by
    simp only [one_smul]
    exact (Finset.sum_attach S id).trans z
  exact one_ne_zero ((linearIndependent_iff'.mp lin) S.attach (fun _ => 1) h
    ⟨φ,center⟩ (Finset.mem_attach _ _))

end Datum
end
end ACSP.Sp.Parameter
