import ACSP.HurwitzCubic
import ACSP.HurwitzModule

/-!
# The untwisted invariant space at a principal level

Work on the linear group, where the simple factor in the quotient
is Sp₆ rather than PSp₆. Extend over Sp₆ by the vanishing of H²,
then use transfer for the cyclic factor of order three.
-/
namespace ACSP.Hurwitz.Words
noncomputable section
variable {k D J : Type} [Field k] [Group D] [Group J]

theorem extend_invariant (p : D →* J) (sur : Function.Surjective p)
    (h2 : VanishingTwo J k) (f : D → k)
    (add : ∀ x y, p x = 1 → p y = 1 → f (x*y) = f x + f y)
    (inv : ∀ g x, p x = 1 → f (g*x*g⁻¹) = f x) :
    ∃ F : D → k, (∀ x y, F (x*y) = F x + F y) ∧ ∀ x, p x = 1 → F x = f x := by
  choose s hs using sur
  let d (x : D) := x * (s (p x))⁻¹
  let a (g h : J) := s g * s h * (s (g*h))⁻¹
  have kd (x : D) : p (d x) = 1 := by simp [d,hs]
  have ka (g h : J) : p (a g h) = 1 := by simp [a,hs]
  have factor (x y : D) : f (d (x*y)) = f (d x) + f (d y) + f (a (p x) (p y)) := by
    have e : d (x*y) = d x * (s (p x) * d y * (s (p x))⁻¹) * a (p x) (p y) := by
      unfold d a
      rw [map_mul]
      group
    have h : p (s (p x) * d y * (s (p x))⁻¹) = 1 := by rw [map_mul,map_mul,kd,mul_one,map_inv,mul_inv_cancel]
    rw [e,add _ _ (by rw [map_mul,kd,h,one_mul]) (ka _ _),add _ _ (kd _) h,inv _ _ (kd _)]
  have coc (g h r : J) :
      f (a (g*h) r) + f (a g h) = f (a g (h*r)) + f (a h r) := by
    have e := congrArg (fun x => f (d x)) (mul_assoc (s g) (s h) (s r))
    simp only [factor,map_mul,hs] at e
    linear_combination e
  obtain ⟨c,hc⟩ := h2 (fun g h => f (a g h)) coc
  let F (x : D) := f (d x) - c (p x)
  have mul (x y) : F (x*y) = F x + F y := by
    unfold F
    rw [factor,hc,map_mul]
    abel
  have one : F 1 = 0 := by
    have e := mul 1 1
    rw [one_mul] at e
    exact (add_left_cancel ((add_zero _).trans e)).symm
  refine ⟨F,mul,fun x hx => ?_⟩
  have e : d x = x * d 1 := by simp [d,hx]
  have t : F x = f x + F 1 := by
    unfold F
    rw [e,add _ _ hx (kd _),hx,map_one,add_sub_assoc]
  rw [t,one,add_zero]

theorem transfer (p : D →* J) (sur : Function.Surjective p) [Fintype J]
    (f : p.ker → k) (add : ∀ x y, f (x*y) = f x + f y) :
    ∃ F : D → k, (∀ x y, F (x*y) = F x + F y) ∧
      ∀ x : p.ker, (∀ g, f (CentralRestriction.conjugate p.ker g x) = f x) →
        F x.val = (Fintype.card J : k) * f x := by
  choose s hs using sur
  let a (x : D) (j : J) : p.ker := ⟨(s (p x * j))⁻¹ * x * s j,by
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,hs,hs]
    group⟩
  have e (x y : D) (j : J) : a (x*y) j = a x (p y*j) * a y j := by
    apply Subtype.ext
    simp only [a,Subgroup.coe_mul,map_mul,mul_assoc]
    group
  refine ⟨fun x => ∑ j, f (a x j),fun x y => ?_,fun x fix => ?_⟩
  · simp only [e,add,Finset.sum_add_distrib]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft (p y)) _ _ (fun _ => rfl)
  have t (j : J) : a x.val j = CentralRestriction.conjugate p.ker (s j)⁻¹ x := by
    apply Subtype.ext
    simp only [a,CentralRestriction.conjugate,MonoidHom.mem_ker.mp x.property,one_mul,inv_inv]
  simp only [t,fix,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

variable [CharP k 2]

theorem linear_vanish (q : D →* H) (sur : Function.Surjective q)
    (sign : q.ker ≤ commutator D)
    (F : D → k) (add : ∀ x y, F (x*y) = F x + F y) (x : D) : F x = 0 := by
  let a : D →* Multiplicative k :=
    { toFun := fun g => .ofAdd (F g)
      map_one' := by
        have e := add 1 1
        rw [one_mul] at e
        exact congrArg Multiplicative.ofAdd (add_left_cancel ((add_zero _).trans e)).symm
      map_mul' g h := congrArg Multiplicative.ofAdd (add g h) }
  have le : q.ker ≤ a.ker := by
    apply sign.trans
    rw [commutator_def]
    apply Subgroup.commutator_le.mpr
    intro u _ v _
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]
  let b := q.liftOfSurjective sur ⟨a,le⟩
  have hit : b (q x) = a x :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨a,le⟩ _
  have h := no_additive_character (fun g => (b g).toAdd)
    (fun g l => by rw [map_mul,toAdd_mul]) (q x)
  rw [hit] at h
  exact h

theorem linear_invariants (q : D →* H) (sur : Function.Surjective q)
    (sign : q.ker ≤ commutator D)
    (d : D →* C₃) (p : D →* J) (onto : Function.Surjective (d.prod p))
    (h2 : VanishingTwo J k)
    (f : D → k)
    (add : ∀ x y, d x = 1 → p x = 1 → d y = 1 → p y = 1 → f (x*y) = f x + f y)
    (inv : ∀ g x, d x = 1 → p x = 1 → f (g*x*g⁻¹) = f x)
    (x : D) (dx : d x = 1) (px : p x = 1) : f x = 0 := by
  have ds : Function.Surjective d := by
    intro a
    obtain ⟨y,hy⟩ := onto (a,1)
    exact ⟨y,congrArg Prod.fst hy⟩
  let r := p.comp d.ker.subtype
  have rs : Function.Surjective r := by
    intro j
    obtain ⟨y,hy⟩ := onto (1,j)
    exact ⟨⟨y,MonoidHom.mem_ker.mpr (congrArg Prod.fst hy)⟩,congrArg Prod.snd hy⟩
  obtain ⟨b,hb,ex⟩ := extend_invariant r rs h2 (fun y => f y.val)
    (fun u v hu hv => add _ _ (MonoidHom.mem_ker.mp u.property) hu
      (MonoidHom.mem_ker.mp v.property) hv)
    (fun g u hu => inv g.val u.val (MonoidHom.mem_ker.mp u.property) hu)
  obtain ⟨F,m,fix⟩ := transfer d ds b hb
  let y : d.ker := ⟨x,MonoidHom.mem_ker.mpr dx⟩
  have same (g : D) : b (CentralRestriction.conjugate d.ker g y) = b y := by
    have e : r (CentralRestriction.conjugate d.ker g y) = 1 := by
      change p (g*x*g⁻¹) = 1
      rw [map_mul,map_mul,px,mul_one,map_inv,mul_inv_cancel]
    rw [ex _ e,ex _ px]
    exact inv g x dx px
  have eq := fix y same
  have three : (Fintype.card C₃ : k) = 1 := by
    rw [show Fintype.card C₃ = 2 + 1 from rfl,Nat.cast_add,CharP.cast_eq_zero k 2,
      zero_add,Nat.cast_one]
  rw [three,one_mul,ex _ px,linear_vanish q sur sign F m] at eq
  exact eq.symm

open groupCohomology CentralRestriction Module

omit [CharP k 2] in
theorem vanishing_two (h : Subsingleton (H2 (Rep.trivial k J k))) : VanishingTwo J k := by
  intro b hb
  let V := Rep.trivial k J k
  have coc : (fun x : J × J => b x.1 x.2) ∈ cocycles₂ V := by
    apply (mem_cocycles₂_iff _).mpr
    intro g l r
    exact (hb g l r).trans (add_comm _ _)
  let z : cocycles₂ V := ⟨_,coc⟩
  obtain ⟨u,hu⟩ := (H2π_eq_zero_iff z).mp (h.elim _ _)
  let v : J → k := u
  refine ⟨fun g => -v g,fun g l => ?_⟩
  have e : v l - v (g*l) + v g = b g l := congrFun hu (g,l)
  rw [← e]
  ring

/-- The dimensions of the untwisted and both nontrivially twisted
invariant spaces. The quotient of the linear group is C₃ × J.
Its kernel must have image N in the projective presentation. -/
theorem invariant_dimensions (q : D →* H) (sur : Function.Surjective q)
    (sign : q.ker ≤ commutator D) (p : D →* J)
    (onto : Function.Surjective ((cubic.comp q).prod p))
    (N : Subgroup H) [N.Normal] (image : ((cubic.comp q).prod p).ker.map q = N)
    (h2 : Subsingleton (H2 (Rep.trivial k J k))) :
    Subsingleton (equivariant (Rep.trivial k H k) N) ∧
      ∀ (z : k) (r : z^2 + z + 1 = 0), finrank k (equivariant (twist z r) N) = 1 := by
  let d := cubic.comp q
  have mem (x : D) (hx : d x = 1) (hy : p x = 1) : q x ∈ N := by
    rw [← image]
    exact ⟨x,MonoidHom.mem_ker.mpr (Prod.ext hx hy),rfl⟩
  constructor
  · have zero (f : equivariant (Rep.trivial k H k) N) : f = 0 := by
      classical
      let b (x : D) : k := if h : q x ∈ N then f.val ⟨q x,h⟩ else 0
      have val (x : D) (h : q x ∈ N) : b x = f.val ⟨q x,h⟩ := by simp [b,h]
      apply Subtype.ext
      funext n
      have hn : n.val ∈ ((cubic.comp q).prod p).ker.map q := (congrArg (fun L : Subgroup H => n.val ∈ L) image).mpr n.property
      obtain ⟨x,hx,e⟩ := hn
      have dx : d x = 1 := congrArg Prod.fst (MonoidHom.mem_ker.mp hx)
      have px : p x = 1 := congrArg Prod.snd (MonoidHom.mem_ker.mp hx)
      have hit : f.val n = b x := by
        rw [val x (mem x dx px)]
        exact congrArg f.val (Subtype.ext e.symm)
      rw [hit]
      apply linear_invariants q sur sign d p onto (vanishing_two h2) b _ _ x dx px
      · intro a c da pa dc pc
        have ma := mem a da pa
        have mc := mem c dc pc
        rw [val a ma,val c mc,val _ (show q (a*c) ∈ N by rw [map_mul]; exact N.mul_mem ma mc)]
        exact (congrArg f.val (show (⟨q (a*c),_⟩ : N) = ⟨q a,ma⟩ * ⟨q c,mc⟩ from
          Subtype.ext (map_mul q a c))).trans (f.property.1 _ _)
      · intro g a da pa
        have ma := mem a da pa
        have eq := f.property.2 (q g) ⟨q a,ma⟩
        have h : q (g*a*g⁻¹) ∈ N := by
          rw [map_mul,map_mul,map_inv]
          exact (conjugate N (q g) ⟨q a,ma⟩).property
        rw [val _ h,val _ ma]
        refine Eq.trans (congrArg f.val (Subtype.ext ?_)) eq
        change q (g*a*g⁻¹) = q g * q a * (q g)⁻¹
        rw [map_mul,map_mul,map_inv]
    exact ⟨fun x y => (zero x).trans (zero y).symm⟩
  intro z r
  obtain ⟨s,hs⟩ := onto (unit,1)
  have ps : p s = 1 := congrArg Prod.snd hs
  have ds : d s = unit := congrArg Prod.fst hs
  apply invariant_line z r N _ (q s) _ ds
  · rw [← image]
    rintro _ ⟨g,hg,rfl⟩
    exact MonoidHom.mem_ker.mpr (congrArg Prod.fst (MonoidHom.mem_ker.mp hg))
  intro g
  obtain ⟨a,rfl⟩ := sur g
  rw [← map_inv,← map_inv,← map_mul,← map_mul,← map_mul]
  apply mem
  · simp [map_mul,mul_right_comm (d s) (d a)]
  simp [ps]

end
end ACSP.Hurwitz.Words
