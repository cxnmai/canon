/**
 * Tree-sitter grammar for Canon (`.cn` files): one statement per line; a
 * line that starts with whitespace continues the statement above it.
 * Formulas are kept flat (binders and parentheses aside): enough structure
 * for highlighting and bracket matching, while Canon itself does the parsing
 * that decides meaning.
 */

const commaSep1 = (rule) => seq(rule, repeat(seq(",", rule)));

module.exports = grammar({
  name: "canon",

  word: ($) => $.identifier,

  extras: ($) => [/[ \t]/, $.comment, $._continuation],

  conflicts: ($) => [[$.binder, $._term]],

  rules: {
    source_file: ($) => seq(repeat(choice(seq($._statement, $._newline), $._newline)), optional($._statement)),

    // A newline ends a statement; a newline followed by indentation continues it.
    _newline: (_) => /\r?\n/,
    _continuation: (_) => token(prec(1, /\r?\n[ \t]+/)),

    comment: (_) => token(seq("--", /[^\n]*/)),

    _statement: ($) => choice($.use, $.declaration, $.definition, $.premise, $.goal, $.rule, $.objection, $.exception, $.preference),

    // `use words.cn`, `use words.cn: citizen, voter`
    use: ($) => seq("use", field("file", $.path), optional(seq(":", commaSep1(field("word", $.identifier))))),

    path: (_) => token(prec(1, /[^\s:"]+\.cn/)),

    // `'person -> bool citizen: is a citizen`, `rain: it rains`
    declaration: ($) => seq(optional(field("type", $._type)), field("name", $.identifier), optional(seq(":", repeat1(field("meaning", $.meaning))))),

    meaning: (_) => token(prec(-1, /([^\-\n]|-[^\-\n])+/)),

    definition: ($) => seq("def", field("name", $.identifier), ":=", field("value", $.formula)),

    premise: ($) =>
      seq("prem", field("label", $.label), optional($.readings), optional($.confidence), ":", field("formula", $.formula), optional($.quote)),

    goal: ($) =>
      seq(
        field("kind", choice("clm", "rfte", "qstn")),
        field("label", $.label),
        optional($.readings),
        optional(seq("from", commaSep1($.label))),
        ":",
        field("formula", $.formula),
        optional($.quote),
      ),

    rule: ($) => seq("rule", field("label", $.label), optional($.readings), ":", field("formula", $.formula), optional($.quote)),

    objection: ($) => seq("obj", field("label", $.label), ":", field("formula", $.formula), optional($.quote)),

    exception: ($) => seq("unl", field("rule", choice($.label, $.identifier)), ":", field("formula", $.formula), optional($.quote)),

    preference: ($) => seq("pref", field("stronger", $.label), "over", field("weaker", $.label)),

    readings: ($) => seq("[", commaSep1($.reading), "]"),

    reading: ($) => choice($.label, $.identifier),

    confidence: ($) => seq("(", $.percentage, ")"),

    // The source's own words.
    quote: (_) => /"[^"\n]*"/,

    formula: ($) => repeat1($._term),

    _term: ($) =>
      choice(
        $.identifier,
        $.number,
        $.percentage,
        $.binder,
        $.parenthesized,
        $.type_variable,
        "not",
        "and",
        "or",
        "ought",
        "may",
        "always",
        "chance",
        "given",
        "=>",
        "=",
        "<",
        "<=",
        ">",
        ">=",
        "+",
        "-",
        "*",
      ),

    // `every p.`, `some x : 'person.`, `chance x.`, `\p : bool.`
    binder: ($) =>
      prec.dynamic(
        1,
        seq(field("quantifier", choice("every", "some", "count", "chance", "\\")), repeat1(field("variable", $.identifier)), optional(seq(":", field("type", $._type))), "."),
      ),

    parenthesized: ($) => seq("(", optional($.formula), ")"),

    _type: ($) => choice($.type_variable, $.primitive_type, $.function_type, seq("(", $._type, ")")),

    function_type: ($) => prec.right(seq($._type, "->", $._type)),

    type_variable: (_) => /'[\p{L}_][\p{L}\p{N}_]*/,

    primitive_type: (_) => choice("bool", "num", "time"),

    label: (_) => /\p{Lu}[\p{L}\p{N}_]*/,

    identifier: (_) => /[\p{Ll}_][\p{L}\p{N}_]*/,

    number: (_) => /\d+/,

    percentage: (_) => /\d+(\.\d+)?%/,
  },
});
