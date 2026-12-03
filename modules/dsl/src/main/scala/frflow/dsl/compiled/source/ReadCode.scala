package frflow.dsl.compiled.source

import frflow.core.code.ReadUnit
import java.nio.file.Paths

/** Code read for a model that speaks of its execution: the TASTy files of the place a class was compiled into,
  * each named by its path there (`ox/internal/ThreadHerd.tasty` is `ox_internal_ThreadHerd`).
  */
object ReadCode:
  /** The file a class was compiled into: its own, or that of the class it is written inside. Definitions written
    * outside any class are in the file of their source file's object (`ox/fork$package.tasty`).
    */
  def of(cls: Class[?]): List[ReadUnit] =
    val name = cls.getName
    val top = if name.contains("$package") then name.take(name.indexOf("$package") + "$package".length)
      else name.takeWhile(_ != '$')
    val file = top.replace('.', '/') + ".tasty"
    of(cls, _ == file)

  /** The files whose paths, from the root of the classes, `keep` takes. */
  def of(cls: Class[?], keep: String => Boolean): List[ReadUnit] =
    val root = Option(cls.getProtectionDomain.getCodeSource).map(s => Paths.get(s.getLocation.toURI).toString)
    def relative(path: String): String = root.filter(path.startsWith).fold(path)(r => path.drop(r.length))
      .dropWhile(_ == '/')
    ReadSource.only(cls, p => keep(relative(p))).collect { case (path, tree) if keep(relative(path)) =>
      ReadUnit(relative(path).stripSuffix(".tasty").replaceAll("[^A-Za-z0-9]", "_"), tree,
        ReadClasses.of(tree, cls.getClassLoader)) }
