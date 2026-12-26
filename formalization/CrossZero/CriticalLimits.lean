module

public import CrossZero.CriticalLogs

@[expose] public section

/-! The positive critical odd coefficient creates an additional
divergence on one side. The other side stays bounded above after
the same subtraction. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Horizontal.Weight.Near
variable {n N : ℕ} {K : Set BasePoint} {c v y ε : ℝ}
  {p : Settings} {b : Chart K n} {w : Weight b N}
  {α : Type*} {F : Filter α} {r Y : α → ℝ} {q : α → Settings}

lemma critical (h : w.Near c v ε p y) (hc : 0 < c) (hK : IsCompact K)
    (hm : p.m = 0) (hd : p.δ = 0) (hg : p.g = 1) (hb : p.b = 2) (hy : 0 ≤ y)
    (hr : Tendsto r F (𝓝 0)) (hq : Tendsto q F (𝓝 p)) (hY : Tendsto Y F (𝓝 y))
    (hs : ∀ᶠ i in F, b.OpenPath c (r i,q i,Y i) ∧ (q i).g = 1) :
    Tendsto (fun i => w.adjustedValue c v (r i,q i,Y i)) F atTop ∧
    Tendsto (fun i => w.adjustedSlope c v (r i,q i,Y i)) F atTop := by
  have ht := hr.prodMk_nhds (hq.prodMk_nhds hY)
  have hp := ht.eventually (h.compare hc hK hm hd)
  have h₁ := (((show Continuous Settings.m by unfold Settings.m;fun_prop).tendsto _).comp hq).mul hY
  have h₂ := ((show Continuous Settings.b by unfold Settings.b;fun_prop).tendsto _).comp hq
  have hu := h₁.eventually (gt_mem_nhds (by norm_num [hm] : p.m*y < 1/4))
  have hs' : Tendsto (fun i => b.rear c (r i) (q i)) F atTop := by
    refine Chart.cost_diverges (b := b) (c := c) (ε := ε) (a := 1) (z := 1/4)
      zero_lt_one (by norm_num) hm.ge (by norm_num [quadratic,hb,hg]) hr hq
      (Z := fun _ => 1/4) tendsto_const_nhds ?_
    filter_upwards [hs,hp,hu] with i hi hh hu'
    have ho := hi.1
    exact ⟨ho.1,by norm_num,(hh ho).1.valid.ready.toStrip,
      fun u hh' => ho.2.2.2 u (Icc_subset_Icc_left (mul_le_mul_of_nonneg_left hu'.le ho.1.le) hh')⟩
  have hb' : ∀ᶠ i in F, (q i).b ∈ Icc (0:ℝ) 3 :=
    h₂.eventually (Icc_mem_nhds (by rw [hb];norm_num) (by rw [hb];norm_num))
  have hh : Tendsto (fun i => b.adjusted c (r i,q i,Y i)) F atTop := by
    have hc' : ContinuousAt (fun x => cutRef c x-offset c x-1) (0,p,y) :=
      ((cutRef_c c hm y).sub (offset_c c p hy)).sub continuousAt_const
    refine tendsto_atTop_mono' F ?_ (hs'.atTop_add (hc'.tendsto.comp ht))
    filter_upwards [hs,hp,hu,hb',(hr.mul_const (1/4)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)*(1/4) < 1))] with i hi he h₃ h₄ h₅
    have ho := hi.1
    exact Chart.adjusted_lower (he ho).2 ⟨ho.1,ho.2.1,ho.2.2.1,hi.2⟩ h₄ h₃.le h₅.le ho
  refine ⟨(hh.atTop_add (h.value.tendsto.comp ht)).congr' ?_,
    (hh.atTop_add ((h.edge_c hc hm hg hd hy).tendsto.comp ht)).congr' ?_⟩
  · filter_upwards [hs,hp] with i hi he
    exact (he hi.1).1.adjusted_eq.1.symm
  · filter_upwards [hs,hp] with i hi he
    exact (he hi.1).1.adjusted_eq.2.symm

lemma favorable (h : w.Near c v ε p y) (hc : 0 < c) (hK : IsCompact K)
    (hm : p.m = 0) (hd : p.δ = 0) (hg : p.g = 1) (hb : p.b < 0) (hy : 0 ≤ y)
    (hr : Tendsto r F (𝓝 0)) (hq : Tendsto q F (𝓝 p)) (hY : Tendsto Y F (𝓝 y))
    (hs : ∀ᶠ i in F, b.OpenPath c (r i,q i,Y i) ∧ (q i).g = 1) :
    ∃ A : ℝ, ∀ᶠ i in F, w.adjustedValue c v (r i,q i,Y i) ≤ A ∧
      w.adjustedSlope c v (r i,q i,Y i) ≤ A := by
  have ht := hr.prodMk_nhds (hq.prodMk_nhds hY)
  have hp := ht.eventually (h.compare hc hK hm hd)
  have h₂ := ((show Continuous Settings.b by unfold Settings.b;fun_prop).tendsto _).comp hq
  let G (x : Zoom) := outletRef c x-offset c x+1+max (w.adjustV c v x) (w.edgeCorrection c v x)
  have hc' : ContinuousAt G (0,p,y) :=
    (((outletRef_c c p y).sub (offset_c c p hy)).add continuousAt_const).add
      (h.value.max (h.edge_c hc hm hg hd hy))
  refine ⟨G (0,p,y)+1,?_⟩
  filter_upwards [hs,hp,h₂.eventually (gt_mem_nhds hb),
    (hc'.tendsto.comp ht).eventually (gt_mem_nhds (lt_add_one _))] with i hi he h₃ h₄
  have ho := hi.1
  have hx := (he ho).1
  have hu := Chart.adjusted_upper (he ho).2 ⟨ho.1,ho.2.1,ho.2.2.1,hi.2⟩ h₃.le hx.interval ho
  rw [hx.adjusted_eq.1,hx.adjusted_eq.2]
  exact ⟨(add_le_add hu (le_max_left _ _)).trans h₄.le,
    (add_le_add hu (le_max_right _ _)).trans h₄.le⟩

end CrossZero.Horizontal.Weight.Near
