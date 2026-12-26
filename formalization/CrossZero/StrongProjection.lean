module

public import CrossZero.PhaseShift

@[expose] public section

/-! A triangular differential equation in the new coordinates with
the same time variable. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Fiber
variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {n : ℕ} {K : Set E} {R : P × E × ℝ → ℝ × ℝ}
  {Z : E → E} {φ : E × ℝ → E} {A : P × E × ℝ → ℝ × ℝ}

def Action (Z : E → E) (φ : E × ℝ → E) (K : Set E) : Prop :=
  ∀ y ∈ K, ∀ᶠ q in 𝓝 (y,(0:ℝ)), φ (q.1,0) = q.1 ∧
    ∀ a b : ℝ, Jet φ q (a • Z q.1,b) ((a+b) • Z (φ q))

def normal (A : P × E × ℝ → ℝ × ℝ) (x : P × E × ℝ) :=
  x.2.2*Real.exp (A x).2

def change (φ : E × ℝ → E) (A : P × E × ℝ → ℝ × ℝ) (x : P × E × ℝ) :=
  (x.1,project φ A x,normal A x)

def reduced (R : P × E × ℝ → ℝ × ℝ) (x : P × E × ℝ) := R (x.1,x.2.1,0)

structure Projection (R : P × E × ℝ → ℝ × ℝ) (Z : E → E) (φ : E × ℝ → E)
    (K : Set E) (n : ℕ) (A : P × E × ℝ → ℝ × ℝ) : Prop where
  smooth : ContDiff ℝ n A
  on_base : ∀ p y, A (p,y,0) = 0
  fixed : ∀ y ∈ K, ∀ᶠ z in 𝓝 y, φ (z,0) = z
  chart : ∀ y ∈ K, ContDiffAt ℝ n (change φ A) ((0:P),y,0)
  law : ∀ᶠ q : P × ℝ in 𝓝 0, ∀ y ∈ K, Jet (change φ A) (q.1,y,q.2)
    (velocity R Z (q.1,y,q.2)) (velocity (reduced R) Z (change φ A (q.1,y,q.2)))

lemma change_jet {x : P × E × ℝ}
    (h : Jet A x (velocity R Z x) (correction R φ A x))
    (hφ : ∀ a b : ℝ, Jet φ (x.2.1,(A x).1) (a • Z x.2.1,b)
      ((a+b) • Z (project φ A x))) :
    Jet (change φ A) x (velocity R Z x) (velocity (reduced R) Z (change φ A x)) := by
  have hi := Jet.identity x (velocity R Z x)
  have hj := (hφ (R x).1 (correction R φ A x).1).comp (f := fun z : P × E × ℝ => (z.2.1,(A z).1)) (x := x)
    (hi.snd.fst.prod h.fst)
  have hk := hi.snd.snd.mul h.snd.exp
  refine (hi.fst.prod (hj.prod hk)).change ?_
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · dsimp only [correction,velocity,change,reduced]
    rw [add_sub_cancel]
  · dsimp only [correction,velocity,change,reduced,normal]
    ring

lemma Shift.projection (h : Shift R Z φ K (n+1) A) (hr : Rates R Z φ K (n+2))
    (hk : IsCompact K) (ha : Action Z φ K) : Projection R Z φ K (n+1) A := by
  have hf (y) (hy : y ∈ K) : ∀ᶠ z in 𝓝 y, φ (z,0) = z :=
    (show ContinuousAt (fun z => (z,(0:ℝ))) y by fun_prop).eventually
      ((ha y hy).mono fun _ he => he.1)
  have hp (y) (hy : y ∈ K) : ContDiffAt ℝ (n+1:ℕ) (change φ A) (0,y,0) := by
    have he : ContDiffAt ℝ (n+1:ℕ) φ (y,(A (0,y,0)).1) := by
      rw [h.on_base]
      exact (hr.move _ hy).of_le (by exact_mod_cast Nat.le_succ (n+1))
    have hd := he.comp (f := fun x : P × E × ℝ => (x.2.1,(A x).1)) (0,y,0)
      (contDiffAt_snd.fst.prodMk h.smooth.contDiffAt.fst)
    exact contDiffAt_fst.prodMk (hd.prodMk (contDiffAt_snd.snd.mul h.smooth.contDiffAt.snd.exp))
  refine ⟨h.smooth,h.on_base,hf,hp,?_⟩
  have he : ∀ᶠ q : P × ℝ in 𝓝 0, ∀ y ∈ K, ∀ a b : ℝ,
      Jet φ (y,(A (q.1,y,q.2)).1) (a • Z y,b) ((a+b) • Z (project φ A (q.1,y,q.2))) := by
    apply hk.eventually_forall_of_forall_eventually
    intro y hy
    have ht : Tendsto (fun q : (P × ℝ) × E => (q.2,(A (q.1.1,q.2,q.1.2)).1))
        (𝓝 (0,y)) (𝓝 (y,0)) := by
      have hc := h.smooth.continuous
      simpa [h.on_base] using (show ContinuousAt
        (fun q : (P × ℝ) × E => (q.2,(A (q.1.1,q.2,q.1.2)).1)) (0,y) by fun_prop).tendsto
    exact (ht.eventually (ha y hy)).mono fun _ h => h.2
  filter_upwards [h.law,he] with q hq he' y hy
  exact change_jet (hq y hy) (he' y hy)

theorem Rates.projection [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]
    (h : Rates R Z φ K (n+2)) (hk : IsCompact K) (ha : Action Z φ K) :
    ∃ A, Projection R Z φ K (n+1) A := by
  obtain ⟨A,hA⟩ := h.shift hk
  exact ⟨A,hA.projection h hk ha⟩

end CrossZero.Fiber
