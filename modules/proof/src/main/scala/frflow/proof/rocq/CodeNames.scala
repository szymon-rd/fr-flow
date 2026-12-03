package frflow.proof.rocq

import frflow.core.anf.{AnfFunction, Code, FunctionKind, OutsideCalls, Plain, Sym}

/** A name for each class of the code and each of its methods, so that a statement and the table of functions name
  * them as the Scala does, not by the texts the JVM knows them by: a Rocq module by the class, holding `class`
  * and each method under its own name. Of two with one name the later are numbered.
  */
final case class CodeNames(classes: List[CodeNames.OfClass]):
  val method: Map[Sym, String] = classes.flatMap(c => c.methods.map((n, s) => s -> s"${c.module}.$n")).toMap
  val ofClass: Map[String, String] = classes.map(c => c.name -> s"${c.module}.class").toMap

  /** The modules, and each name as one a proof's first step unfolds (`alone_enter`). */
  def text: String =
    val unfolded = (ofClass.values ++ method.values).toList.sorted.mkString(" ")
    val hint = if unfolded.isEmpty then Nil else List(s"#[global] Hint Unfold $unfolded : frflow_code.")
    (classes.map(_.text) ++ hint).mkString("\n\n")

object CodeNames:
  final case class OfClass(module: String, name: String, methods: List[(String, Sym.Member)]):
    def text: String =
      val each = methods.map((n, s) =>
        s"  Definition $n : sym := Member class ${RocqAnf.text(s.name)} ${RocqAnf.text(s.signature)}.")
      (s"Module $module." :: s"  Definition class : string := ${RocqAnf.text(name)}." :: each)
        .mkString("\n") + s"\nEnd $module."

  /** Names a module or a definition cannot take: Rocq's own words and those its library's notations reserve, what
    * the modules themselves are written with, and the modules of the library a proof names.
    */
  private val taken = Set("class", "sym", "string", "Member", "_", "as", "at", "by", "cofix", "else", "end",
    "exists", "exists2", "fix", "for", "forall", "fun", "if", "in", "is", "let", "match", "mod", "of", "return",
    "then", "using", "where", "with", "Prop", "Set", "Type", "SProp", "Axiom", "CoFixpoint", "Definition",
    "Fixpoint", "Hypothesis", "Parameter", "Theorem", "Variable", "List", "String", "Ascii", "Nat", "Z", "N",
    "Pos", "Bool", "Option", "Lia", "Anf", "Prims", "Tree", "Value", "Table")

  /** The names of a code's classes and methods, as its module of functions gives them. */
  def ofCode(code: Code): CodeNames = of(code(OutsideCalls).functions)

  def of(functions: List[AnfFunction[?]]): CodeNames =
    val owners = functions.map(_.kind).collect {
      case FunctionKind.Method(Sym.Member(owner, _, _)) => owner
      case FunctionKind.Init(cls)                       => cls
    }.distinct
    val modules = distinct(owners.map(o => Plain(o.split('.').last)), Set.empty)
    CodeNames(owners.zip(modules).map((owner, module) => OfClass(module, owner, methodsOf(owner, functions))))

  private def methodsOf(owner: String, functions: List[AnfFunction[?]]): List[(String, Sym.Member)] =
    val syms = functions.map(_.kind).collect { case FunctionKind.Method(s @ Sym.Member(`owner`, _, _)) => s }
    distinct(syms.map(s => Plain(s.name)), Set.empty).zip(syms)

  /** Each name as it stands where it is free, and numbered where it is taken. */
  private def distinct(names: List[String], used: Set[String]): List[String] = names match
    case Nil          => Nil
    case name :: rest =>
      val free = LazyList.from(1).map(i => if i == 1 then name else s"${name}_$i")
        .find(n => !used(n) && !taken(n)).get
      free :: distinct(rest, used + free)
