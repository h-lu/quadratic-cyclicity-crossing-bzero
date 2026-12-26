module

public import CrossZero.HorizontalDeviation

@[expose] public section

/-! The local horizontal chart, including inverse maps and a
differential identity with both rates evaluated on the zero section. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal
open Fiber
variable {A : Point → Plane} {c w : ℝ} {y : BasePoint} {n : ℕ} {K : Set BasePoint}

def subtract (A : Point → Plane) (x : State) : State :=
  (x.1,x.2.1,x.2.2-graph A (x.1,x.2.1))

def insertGraph (A : Point → Plane) (x : State) : State :=
  (x.1,x.2.1,graph A (x.1,x.2.1)+x.2.2)

@[simp] lemma cancel_sub (A : Point → Plane) (x : State) : subtract A (insertGraph A x) = x := by
  simp [subtract,insertGraph]

@[simp] lemma cancel_insert (A : Point → Plane) (x : State) : insertGraph A (subtract A x) = x := by
  simp [subtract,insertGraph]

@[simp] lemma graph_zero (A : Point → Plane) (y : BasePoint) : graph A (0,y) = 0 := by
  simp [graph,value,pre]

@[simp] lemma sub_zero (A : Point → Plane) (y : BasePoint) : subtract A (0,y,0) = (0,y,0) := by
  simp [subtract]

lemma subtract_c {r : ℕ∞ω} (ha : ContDiff ℝ r A) : ContDiff ℝ r (subtract A) :=
  contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_snd.snd.sub
    ((graph_c ha).comp (f := fun z : State => (z.1,z.2.1)) (contDiff_fst.prodMk contDiff_snd.fst))))

lemma insert_c {r : ℕ∞ω} (ha : ContDiff ℝ r A) : ContDiff ℝ r (insertGraph A) :=
  contDiff_fst.prodMk (contDiff_snd.fst.prodMk (((graph_c ha).comp
    (f := fun z : State => (z.1,z.2.1)) (contDiff_fst.prodMk contDiff_snd.fst)).add contDiff_snd.snd))

lemma subtract_jet (ha : Differentiable ℝ A) (h : sectionTangent reversed A c y) (w : ℝ) :
    Jet (subtract A) (insertGraph A (c,y,w)) (field (insertGraph A (c,y,w)))
      (velocity (rates A) Z (c,y,w)) := by
  let x := insertGraph A (c,y,w)
  let r := (rates A (c,y,w)).1
  have hg : Jet (graph A) (c,y) (0,r • Z y)
      (r*((2-y.χ)*graph A (c,y)+excess A (c,y))) := by
    refine ⟨(graph_jet ha _).diff,?_⟩
    rw [show ((0:ℝ),r • Z y) = r • ((0:ℝ),Z y) by simp,map_smul,smul_eq_mul,
      (graph_jet ha (c,y)).eq]
  have hi := Jet.identity x (field x)
  have hd := hg.comp (f := fun z : State => (z.1,z.2.1)) (x := x) (hi.fst.prod hi.snd.fst)
  refine (hi.fst.prod (hi.snd.fst.prod (hi.snd.snd.sub hd))).change ?_
  exact Prod.ext rfl (Prod.ext rfl (deviation_eq (w := w) h))

structure Chart (K : Set BasePoint) (n : ℕ) where
  A : Point → Plane
  B : State → Plane
  G : State → State
  coefficients : Section reversed K (n+3) (1/2) A
  projection : Projection (rates A) Z move K (n+1) B
  inverse : ∀ y ∈ K, InverseAt (change move B) G (n+1) (0,y,0)

theorem chart (hk : IsCompact K) (n : ℕ) : Nonempty (Chart K n) := by
  obtain ⟨A,hA⟩ := solve hk (n+2)
  obtain ⟨B,hB⟩ := (has_rates (n := n+2) hA.smooth K).projection hk (action K)
  obtain ⟨G,hG⟩ := hB.inverse hk
  exact ⟨⟨A,B,G,hA,hB,hG⟩⟩

namespace Chart
variable (b : Chart K n)

def rect (x : State) := change move b.B (subtract b.A x)
def back (x : State) := insertGraph b.A (b.G x)
def model (x : State) := velocity (reduced (rates b.A)) Z x
def pi (x : Point) := drive b.A x
def decay (x : Point) := (rates b.A (x.1,x.2,0)).2

lemma model_eq (x : State) : b.model x =
    (0,b.pi (x.1,x.2.1) • Z x.2.1,-b.decay (x.1,x.2.1)*x.2.2) := by
  simp [model,velocity,reduced,rates,pi,decay,drive]

@[simp] lemma rect_graph (c : ℝ) (y : BasePoint) :
    b.rect (c,y,graph b.A (c,y)) = (c,y,0) := by
  simp [rect,subtract,change,project,normal,b.projection.on_base]

@[simp] lemma rect_zero (y : BasePoint) : b.rect (0,y,0) = (0,y,0) := by
  simpa using b.rect_graph 0 y

lemma coeff_c : ContDiff ℝ (n+1:ℕ) b.A :=
  b.coefficients.smooth.of_le (by exact_mod_cast (show n+1 ≤ n+3 by omega))

lemma rect_c (hy : y ∈ K) : ContDiffAt ℝ (n+1:ℕ) b.rect (0,y,0) := by
  have h : ContDiffAt ℝ (n+1:ℕ) (change move b.B) (subtract b.A (0,y,0)) := by
    rw [sub_zero]; exact b.projection.chart _ hy
  exact h.comp _ (f := subtract b.A) (subtract_c b.coeff_c).contDiffAt

lemma inverse_at (hy : y ∈ K) : InverseAt b.rect b.back (n+1) (0,y,0) := by
  have hG := b.inverse y hy
  have he : change move b.B ((0:ℝ),y,0) = (0,y,0) := by
    simp [change,project,normal,b.projection.on_base]
  have hc := hG.smooth
  have hr := hG.right
  rw [he] at hc hr
  constructor
  · rw [rect_zero]
    exact (insert_c b.coeff_c).contDiffAt.comp _ (f := b.G) hc
  · have ht : Tendsto (subtract b.A) (𝓝 (0,y,0)) (𝓝 (0,y,0)) := by
      simpa using (subtract_c b.coeff_c).continuous.tendsto ((0:ℝ),y,0)
    filter_upwards [ht.eventually hG.left] with z hz
    rw [back,rect,hz,cancel_insert]
  · rw [rect_zero]
    filter_upwards [hr] with x hx
    rw [rect,back,cancel_sub,hx]

theorem law :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, ∀ y ∈ K,
      Jet b.rect (insertGraph b.A (q.1,y,q.2)) (field (insertGraph b.A (q.1,y,q.2)))
        (b.model (b.rect (insertGraph b.A (q.1,y,q.2)))) := by
  filter_upwards [b.projection.law,continuousAt_fst.eventually b.coefficients.law]
    with q hq hc y hy
  have ht := subtract_jet (b.coeff_c.differentiable (by simp)) (hc y hy).1 q.2
  let x := insertGraph b.A (q.1,y,q.2)
  have hh : Jet (change move b.B) (subtract b.A x) (velocity (rates b.A) Z (q.1,y,q.2))
      (b.model (b.rect x)) := by
    dsimp only [rect,x]
    rw [cancel_sub]
    exact hq y hy
  exact hh.comp (f := subtract b.A) ht

end Chart
end CrossZero.Horizontal
