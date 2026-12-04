package frflow.api.view.whole

/** How a consistency obligation stands (owner §15, §18): Rocq checked the witnesses, or not ("consistency not
  * proven", its own status).
  */
enum GroupStatus:
  case Proven, NotProven
