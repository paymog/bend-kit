import Base
import ./LAWS.bend as Laws
import ./route-proof.bend as Route
import ./pattern-proof.bend as Pattern
import ./index-proof.bend as Index

def Laws.route_matches(want,method,p,path):
  Route.admits(want,method,p,path)

def Laws.route_binds_parameters(want,method,p,path):
  Route.route(want,method,p,path)

def Laws.route_literal_match_has_no_bindings(method,p,path,segments,query,authority,lit,parsed):
  Route.literal.route(method,p,path,segments,query,authority,lit,parsed)

def Laws.pattern_rejects_bad_parameter_names(tail,bad):
  Pattern.reject(tail,bad)
