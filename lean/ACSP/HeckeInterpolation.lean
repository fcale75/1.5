import ACSP.FixedJointClass

/-! # Interpolating the action of Hecke operators on a subspace

For a single vector x, extend the assignment Frob(q) ↦ T_q x to a
continuous class function invariant under inertia at p. The vectors
for which this works form a subspace, even without an integral eigenbasis.
-/
namespace ACSP.Hecke
open Matrix
noncomputable section
variable {G I Q K : Type} [Group G] [TopologicalSpace G] [NormedField K]
    (fr : Q → G) (H : Subgroup G) (T : Q → Module.End K (I → K))

def interpolated : Submodule K (I → K) where
  carrier := {x | ∃ f : G → I → K, (∀ i, Continuous (fun g => f g i)) ∧
    (∀ a b, IsConj a b → f a = f b) ∧ (∀ a ∈ H, ∀ g, f (a*g) = f g) ∧
    ∀ q, f (fr q) = T q x}
  zero_mem' := ⟨fun _ => 0,fun _ => continuous_const,fun _ _ _ => rfl,
    fun _ _ _ => rfl,fun q => (map_zero _).symm⟩
  add_mem' := by
    rintro x y ⟨f,cf,jf,hf,tf⟩ ⟨g,cg,jg,hg,tg⟩
    refine ⟨fun a => f a + g a,fun i => (cf i).add (cg i),?_,?_,?_⟩
    · intro a b h
      simp only [jf a b h,jg a b h]
    · intro a h b
      simp only [hf a h,hg a h]
    · intro q
      simp only [tf,tg,map_add]
  smul_mem' := by
    rintro c x ⟨f,cf,jf,hf,tf⟩
    refine ⟨fun a => c • f a,fun i => continuous_const.mul (cf i),?_,?_,?_⟩
    · intro a b h
      simp only [jf a b h]
    · intro a h b
      simp only [hf a h]
    · intro q
      simp only [tf,map_smul]

theorem trace_interpolated (ρ : G →* GL (Fin 2) K)
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j)) (unr : H ≤ ρ.ker)
    {x : I → K} (eig : ∀ q, T q x = (ρ (fr q)).val.trace • x) :
    x ∈ interpolated fr H T := by
  refine ⟨fun g => (ρ g).val.trace • x,?_,?_,?_,fun q => (eig q).symm⟩
  · intro i
    have c : Continuous (fun g => (ρ g).val.trace) :=
      continuous_finsetSum Finset.univ (fun j _ => ct j j)
    exact c.mul continuous_const
  · intro a b h
    simp only [TwoLines.trace_eq (ρ.map_isConj h)]
  · intro a ha g
    simp only [map_mul,MonoidHom.mem_ker.mp (unr ha),one_mul]

end
end ACSP.Hecke
