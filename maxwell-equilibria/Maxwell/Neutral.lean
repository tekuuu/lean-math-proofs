import Maxwell.NeutralLocal
import Maxwell.NeutralIndex

namespace Maxwell

/-- Three noncollinear neutral charges have one equilibrium with the stated
planar and ambient Hessian classifications. -/
theorem neutralThreeChargeTheorem : Maxwell.NeutralThreeChargeTheorem := by
  intro q a ha hq hQ
  have hlocal (x) (hx : Equilibrium q a x) := neutral_equilibrium_classification ha hq hQ hx
  refine ⟨NeutralIndex.existsUnique_of_local_classification q a ha hq hQ ?_ ?_, hlocal⟩
  · exact fun x hx => (hlocal x hx).2.2.2.1
  · exact fun x hx => (hlocal x hx).2.2.1

end Maxwell
