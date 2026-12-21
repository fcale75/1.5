import ACSP.MilnorTranslation

/-! # Germs of continuous symbols and translation of a local section -/
namespace ACSP.Milnor
noncomputable section
variable {K L : Type} [Field K] [Field L]
open Filter Topology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {P : Type} [NontriviallyNormedField P]

def symbolsAt (x : X) : AddSubgroup (X → KTwo P) where
  carrier := {c | ∃ (n : ℕ) (a b : Fin n → X → Pˣ),
    (∀ i, ContinuousAt (a i) x) ∧ (∀ i, ContinuousAt (b i) x) ∧
      ∀ᶠ y in 𝓝 x, c y = ∑ i, symbol (a i y) (b i y)}
  zero_mem' := ⟨0,fun _ _ => 1,fun _ _ => 1,fun _ => continuousAt_const,
    fun _ => continuousAt_const,by simp⟩
  neg_mem' := by
    rintro c ⟨n,a,b,ha,hb,e⟩
    refine ⟨n,fun i y => (a i y)⁻¹,b,fun i => (ha i).inv,hb,?_⟩
    filter_upwards [e] with y h
    simp only [Pi.neg_apply,h,inverse_symbol,Finset.sum_neg_distrib]
  add_mem' := by
    rintro c d ⟨n,a,b,ha,hb,e⟩ ⟨m,r,s,hr,hs,f⟩
    have ct (l : Fin n → X → Pˣ) (u : Fin m → X → Pˣ)
        (hl : ∀ i, ContinuousAt (l i) x) (hu : ∀ i, ContinuousAt (u i) x) :
        ∀ i, ContinuousAt (Fin.append l u i) x := by
      intro i
      cases i using Fin.addCases with
      | left i => rw [Fin.append_left]; exact hl i
      | right i => rw [Fin.append_right]; exact hu i
    refine ⟨n+m,Fin.append a r,Fin.append b s,ct a r ha hr,ct b s hb hs,?_⟩
    filter_upwards [e,f] with y h k
    rw [Pi.add_apply,h,k,Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]

theorem symbols_comp {c : X → KTwo P} {f : Y → X} {y : Y}
    (h : c ∈ symbolsAt (f y)) (ct : ContinuousAt f y) : c ∘ f ∈ symbolsAt y := by
  obtain ⟨n,a,b,ha,hb,e⟩ := h
  exact ⟨n,fun i => a i ∘ f,fun i => b i ∘ f,fun i => (ha i).comp ct,fun i => (hb i).comp ct,
    ct.eventually e⟩

variable {R : Type} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]

def RegularOn (B : Law P R) (U : Set R) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, x*y ∈ U → (fun p : R × R => B.c p.1 p.2) ∈ symbolsAt (x,y)

theorem regular_difference {B : Law P R} {U : Set R} (reg : RegularOn B U)
    {u : R → R} (cu : Continuous u) (good : ∀ g, u g ∈ U ∧ g*u g ∈ U)
    {f t : X → R} (cf : Continuous f) (ct : Continuous t) (x : X)
    (h : (u (f x))⁻¹*t x ∈ U) (a : t x ∈ U) (b : f x*t x ∈ U) :
    (fun y => B.difference u (f y) (t y)) ∈ symbolsAt x := by
  let l := fun y => (u (f y))⁻¹*t y
  have cl : Continuous l := (cu.comp cf).inv.mul ct
  have e : f x*u (f x) * l x ∈ U := by simpa [l,mul_assoc] using b
  have d : u (f x) * l x ∈ U := by simpa [l] using a
  exact (symbolsAt x).sub_mem
    (symbols_comp (f := fun y => (f y*u (f y),l y)) (reg _ (good _).2 _ h e)
      ((cf.mul (cu.comp cf)).prodMk cl).continuousAt)
    (symbols_comp (f := fun y => (u (f y),l y)) (reg _ (good _).1 _ h d)
      ((cu.comp cf).prodMk cl).continuousAt)

end
end ACSP.Milnor
