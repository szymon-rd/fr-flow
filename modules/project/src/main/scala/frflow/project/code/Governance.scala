package frflow.project.code

import frflow.core.name.{NodeId, RelPath}
import frflow.core.spec.Statement
import frflow.core.Theory

/** The code each node governs: each design's files, whole (owner §38). */
object Governance:
  def of(t: Theory, files: List[RelPath]): Map[NodeId, List[RelPath]] =
    t.nodes.flatMap(s => declared(s.node.statement).flatMap(under(_, files)).map(s.node.id -> _))
      .groupMap(_._1)(_._2).view.mapValues(_.distinct.sorted).toMap

  /** A design's path: the files under it, or the path itself (missing, or a file not among the sources). */
  private def under(g: RelPath, files: List[RelPath]): List[RelPath] = files.filter(_.isUnder(g)) match
    case Nil   => List(g)
    case found => found

  private def declared(s: Statement): List[RelPath] = s match
    case Statement.Design(gs) => gs.toList
    case _                    => Nil
