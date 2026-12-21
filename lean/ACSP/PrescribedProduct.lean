import ACSP.SplitRegular
import ACSP.InertFamily

/-!
# Lemma 4.15 at the prescribed split places

All operators are supported on the chosen subgroup R. This allows
the even valuation result to be applied at every good inert place
commuting with R, independently of the depth.
-/
namespace ACSP.Balls
open ClassSet Sp.Line Matrix Module
noncomputable section
variable {T k K J G : Type} [Field k] [Group T] [Group K] [Group G]
    [TopologicalSpace T] [IsTopologicalGroup T] {Δ : Subgroup T} {θ : T ≃* T}
    {W Z : Submodule k (T → k)} {j : K →* T} {i : G →* T}
    {A : W →ₗ[k] T → k}

omit [TopologicalSpace T] [IsTopologicalGroup T] in
theorem post_preserves {s t : T} (comm : Commute s t)
    {c : k} (eq : post W s A = c • A) :
    post W s (post W t A) = c • post W t A := by
  rw [← LinearEquiv.mul_apply,← map_mul,comm.eq,map_mul,LinearEquiv.mul_apply,eq,map_smul]

def Prescribed (j : K →* T) (Δ : Subgroup T) (R : Subgroup T)
    (v : J → OddPlace T k Δ) (m : J → ℕ)
    (W Z : Submodule k (T → k)) (z : T → k) : Prop :=
  z ∈ functions k Δ ∧ z 1 ≠ 0 ∧ (∀ g : K, ∀ t, z (t*j g) = z t) ∧
    (∀ l, ∃ C, SplitRegular C ∧ (v l).TraceCharacter (m l) C z) ∧
    ∃ (d : Dual k W ≃ₗ[k] Z) (A : W →ₗ[k] T → k) (B : Z →ₗ[k] T → k),
      A ∈ operators R W ∧ B ∈ operators R Z ∧ z = product d A B

theorem Paired.prescribed [Finite J] (H : Paired j W Z)
    (le : W ≤ functions k Δ) (lz : Z ≤ functions k Δ)
    (v : J → OddPlace T k Δ) (M : ∀ l, (v l).MatrixAt θ)
    (comm : ∀ l n, l ≠ n → ∀ g h, Commute ((v l).i g) ((v n).i h))
    (R : Subgroup T) (inside : ∀ l g, (v l).i g ∈ R)
    (central : ∀ t ∈ R, ∀ g, Commute (j g) t)
    (pres : ∀ s ∈ R, θ.symm s ∈ R)
    (Q : ℕ) (α : k ≃+* k) (coeff : ∀ x, α x = x^Q)
    (tw : ∀ z, z ∈ Z ↔ ∃ w ∈ W, z = fun t => w (θ t)^Q)
    (sph : ∀ l, (v l).Spherical W.subtype)
    (odd : ∀ l, (2:(v l).F) ≠ 0)
    (split : ∀ l, ∃ s : (v l).F, s ≠ 0 ∧
      -((Q:(v l).F) * (v l).red (M l).a.val) = s^2)
    (strong : Dense {t : T | ∃ δ ∈ Δ, ∃ g, t = δ * i g})
    (spare : ∀ g, i g ∈ R)
    (other : ∀ l g h, Commute ((v l).i g) (i h)) (m : J → ℕ) :
    ∃ z, Prescribed j Δ R v m W Z z := by
  obtain ⟨y,hy,ny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot H.first.ne
  obtain ⟨A,op,ne,up⟩ := all_places v m comm R inside le ⟨y,hy,H.first.varies _ hy ny⟩ sph
  choose a na upper using up
  obtain ⟨B,ob,nb,lower⟩ := second_operator v M comm R inside pres Q α coeff tw m a op ne upper
  obtain ⟨d,hd⟩ := H.dual
  have inj := H.second.injective (operators_equivariant ob central H.second) nb
  obtain ⟨g,h,nz⟩ := product_nonzero d strong (operators_automorphic op le)
    (operators_automorphic ob lz) ne inj
  let A' := post W (i g) A
  let B' := post Z (i h) B
  have oa : A' ∈ operators R W := operators_post op (spare g)
  have ob' : B' ∈ operators R Z := operators_post ob (spare h)
  have := H.first.finite
  refine ⟨product d A' B',product_automorphic _ _ _ (operators_automorphic oa le)
    (operators_automorphic ob' lz),nz,product_fixed d A' B' H hd
    (operators_equivariant oa central H.first) (operators_equivariant ob' central H.second),
    ?_,d,A',B',oa,ob',rfl⟩
  intro l
  let r := -((Q:(v l).F)*(v l).red (M l).a.val)
  refine ⟨characterMatrix (a l) r,?_,trace_character (v l) d ?_ ?_⟩
  · obtain ⟨s,ns,e⟩ := split l
    unfold r
    rw [e]
    exact regular_matrix (odd l) (na l) ns
  · exact fun X u hu => post_preserves (other l u g) (upper l X u hu)
  · exact fun X u hu => post_preserves (other l u h) (lower l X u hu)

variable {R : Subgroup T} {v : J → OddPlace T k Δ} {m : J → ℕ} {z : T → k}

omit [IsTopologicalGroup T] in
theorem Prescribed.even {P : Type} [Field P] [TopologicalSpace P] [IsTopologicalRing P]
    [CharZero P] [LocallyCompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    (h : Prescribed j Δ R v m W Z z) {D : Local k T P} {a : P}
    (pair : LocalPair D a W Z) (apart : ∀ s ∈ R, ∀ g, Commute (D.i g) s) :
    EvenSpectrum D.i D.ψ D.d.O z := by
  obtain ⟨_,_,_,_,d,A,B,oa,ob,rfl⟩ := h
  exact pair.2 d A B (operators_away oa apart) (operators_away ob apart)

end
end ACSP.Balls
